import Langlands.Global.AdelicExponentOrbitSpan

/-! # Strict exponent bounds from normalized vanishing along a split ray -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints HarishChandraSchwartz

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "A" => AdelicGroupPoints F G
local notation "P" => fam.P J
local notation "S" => fam.positiveSplitComponent J
local notation "j" => map F P G (fam.p J)
local notation "Fun" => A → ℂ

attribute [local instance] positiveSplitComponentCommGroup

private def rayVanishing (a : S) : Submodule ℂ Fun where
  carrier := {f | ∀ g : A, Tendsto
    (fun n : ℕ => (fam.halfModulus J a.val)⁻¹ ^ n * f (j a.val ^ n * g)) atTop (𝓝 0)}
  zero_mem' := by
    intro g
    simpa only [Pi.zero_apply, mul_zero] using (tendsto_const_nhds (x := (0 : ℂ)))
  add_mem' := by
    intro f h hf hh g
    simpa only [Pi.add_apply, mul_add, add_zero] using (hf g).add (hh g)
  smul_mem' := by
    intro z f hf g
    have heq (n : ℕ) :
        (fam.halfModulus J a.val)⁻¹ ^ n * (z • f) (j a.val ^ n * g) =
          z * ((fam.halfModulus J a.val)⁻¹ ^ n * f (j a.val ^ n * g)) := by
      rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    simpa only [heq, mul_zero] using (tendsto_const_nhds (x := z)).mul (hf g)

private theorem rayVanishing_shift (a b : S) {f : Fun} (hf : f ∈ fam.rayVanishing J a) :
    fam.splitComponentRepresentation J b f ∈ fam.rayVanishing J a := by
  intro g
  have hcomm : Commute (j a.val) (j b.val) :=
    (show Commute a b from Commute.all a b).map ((j).toMonoidHom.comp (fam.positiveSplitComponent J).subtype)
  have heq (n : ℕ) : j b.val * (j a.val ^ n * g) = j a.val ^ n * (j b.val * g) := by
    rw [← mul_assoc, (hcomm.pow_left n).eq.symm, mul_assoc]
  change Tendsto (fun n : ℕ => (fam.halfModulus J a.val)⁻¹ ^ n *
    f (j b.val * (j a.val ^ n * g))) atTop (𝓝 0)
  simpa only [heq] using hf (j b.val * g)

/-- If a finite exponent sum tends to zero after half-modulus normalization along
a positive split ray from every starting point, every nonzero component has
normalized character modulus strictly below one at the ray step. -/
def NormalizedExponentRayVanishingStatement : Prop :=
  ∀ (a : S) (f : Fun) (s : Finset (ComplexCharacterParameter F P))
    (c : ComplexCharacterParameter F P → Fun),
    f = ∑ mu ∈ s, c mu →
    (∀ mu ∈ s, fam.HasExponent J mu (c mu)) →
    (∀ g : A, Tendsto (fun n : ℕ => (fam.halfModulus J a.val)⁻¹ ^ n * f (j a.val ^ n * g)) atTop (𝓝 0)) →
    ∀ mu ∈ s, c mu ≠ 0 → ‖parameterPower F P mu a.val‖ < 1

set_option maxHeartbeats 1200000 in
theorem normalizedExponentRayVanishing : fam.NormalizedExponentRayVanishingStatement J := by
  intro a f s c hsum hExp hvan mu hmu hnonzero
  let V := fam.rayVanishing J a
  have hspan : fam.splitComponentOrbitSpan J f ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact fam.rayVanishing_shift J a b hvan
  have hc : c mu ∈ V := hspan (hsum ▸
    fam.exponentComponent_mem_splitComponentOrbitSpan J hExp mu hmu)
  let R := fam.splitComponentRepresentation J
  let z := parameterPower F P (mu + halfModulusParameter F P) a.val
  have hGen := fam.mem_jointGenEigenspace_of_hasUnnormalizedExponent J
    ((fam.hasExponent_iff J mu _).mp (hExp mu hmu))
  obtain ⟨k, hk⟩ := (mem_jointGenEigenspace.mp hGen) a
  obtain ⟨m, hm0, hm⟩ := exists_pow_apply_eigen (R a) z hnonzero hk
  have hiter (n : ℕ) : ((R a - z • 1) ^ n) (c mu) ∈ V := by
    induction n with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hc
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      exact V.sub_mem (fam.rayVanishing_shift J a a ih) (V.smul_mem _ ih)
  let w := ((R a - z • 1) ^ m) (c mu)
  obtain ⟨g, hg⟩ : ∃ g : A, w g ≠ 0 := Function.ne_iff.mp hm0
  have heigen (y : A) : w (j a.val * y) = z * w y := congrFun hm y
  have hpow (n : ℕ) : w (j a.val ^ n * g) = z ^ n * w g := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, heigen, ih, pow_succ', mul_assoc]
  have hlim : Tendsto (fun n : ℕ => (fam.halfModulus J a.val)⁻¹ ^ n *
      w (j a.val ^ n * g)) atTop (𝓝 0) :=
    (show w ∈ fam.rayVanishing J a from hiter m) g
  have hvalue : (fam.halfModulus J a.val)⁻¹ * z = parameterPower F P mu a.val := by
    dsimp only [z, halfModulus]
    have hr : parameterPower F P (halfModulusParameter F P) a.val ≠ 0 := Complex.exp_ne_zero _
    rw [parameterPower_add, mul_left_comm, inv_mul_cancel₀ hr, mul_one]
  have hnorm (n : ℕ) : ‖(fam.halfModulus J a.val)⁻¹ ^ n * w (j a.val ^ n * g)‖ =
      ‖parameterPower F P mu a.val‖ ^ n * ‖w g‖ := by
    rw [hpow, ← mul_assoc, ← mul_pow, hvalue, norm_mul, norm_pow]
  by_contra! hlarge
  have hnonpos : ‖w g‖ ≤ 0 := ge_of_tendsto (by simpa only [norm_zero, hnorm] using hlim.norm)
    (Eventually.of_forall fun n => le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hlarge))
  exact hg (norm_eq_zero.mp (le_antisymm hnonpos (norm_nonneg _)))

end Langlands.Global.StandardParabolicFamily
