import Langlands.Endoscopy.TorusLLC.Reciprocity
import Langlands.Topology.ComplexCharacterExtension

/-! # Continuous cocycles on the real Weil group -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open Weil.Archimedean Weil.Archimedean.RealWeil Cover Multiplicative

local notation "Γ" => Gal(AlgebraicClosure ℝ/ℝ)
local notation "q" => MW.realWeilProjection
local notation "σ" => MW.realWeilProjection j

@[simp] theorem realProjection_ofComplex (u : ℂˣ) : q (ofComplex u) = 1 := by
  rw [realWeilProjection_apply, toGalois_ofComplex, map_one]

theorem realProjection_j_inv : (σ)⁻¹ = σ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, j_sq, realProjection_ofComplex]

/-- The two components in coordinates convenient for the cocycle identity. -/
theorem realWeil_cases (w : RealWeil) :
    (∃ u, w = ofComplex u) ∨ (∃ u, w = ofComplex u * j) := by
  rcases w with ⟨u, _ | _⟩
  · exact .inl ⟨u, rfl⟩
  · refine .inr ⟨u, RealWeil.ext ?_ rfl⟩
    change u = u * 1 * 1
    rw [mul_one, mul_one]

variable {M : Type} [AddCommGroup M] (ρ : Representation ℤ Γ M)

theorem realDual_smul (a : AnalyticDual ρ) (m : M) :
    AnalyticDual.coordinates ρ (σ • a) m = AnalyticDual.coordinates ρ a (ρ σ m) := by
  change AnalyticDual.coordinates ρ a (ρ (σ)⁻¹ m) = _
  rw [realProjection_j_inv]

variable (z : ordinaryCocycles ρ q)

/-- Restriction to the identity component is a continuous homomorphism. -/
def realRestriction : ℂˣ →ₜ* AnalyticDual ρ where
  toFun u := z.val (ofComplex u)
  continuous_toFun := z.val.continuous.comp ofComplex.continuous
  map_mul' u v := by rw [map_mul, z.property, realProjection_ofComplex, one_smul]
  map_one' := by
    apply mul_left_cancel (a := z.val (ofComplex 1))
    have h := z.property (ofComplex 1) (ofComplex 1)
    rw [realProjection_ofComplex, one_smul, ← map_mul, one_mul] at h
    exact h.symm.trans (mul_one _).symm

theorem realRestriction_star (u : ℂˣ) :
    realRestriction ρ z (star u) = σ • realRestriction ρ z u := by
  apply mul_right_cancel (b := z.val j)
  change z.val (ofComplex (star u)) * z.val j = (σ • z.val (ofComplex u)) * z.val j
  have h := z.property j (ofComplex u)
  rw [j_mul_ofComplex, z.property, realProjection_ofComplex, one_smul] at h
  exact h.trans (mul_comm _ _)

theorem realRestriction_neg_one : realRestriction ρ z (-1) = z.val j * (σ • z.val j) := by
  change z.val (ofComplex (-1)) = _
  rw [← j_sq, z.property]

theorem realCocycle_odd (u : ℂˣ) :
    z.val (ofComplex u * j) = realRestriction ρ z u * z.val j := by
  rw [z.property, realProjection_ofComplex, one_smul]
  rfl

theorem realBounded_iff : IsBoundedCochain z.val ↔
    ∃ U : Set (AnalyticDual ρ), IsCompact U ∧ ∀ u, realRestriction ρ z u ∈ U := by
  constructor
  · rintro ⟨U, hU, hu⟩
    exact ⟨U, hU, fun u => hu (ofComplex u)⟩
  · rintro ⟨U, hU, hu⟩
    refine ⟨U ∪ ((fun a => a * z.val j) '' U),
      hU.union (hU.image (continuous_id.mul continuous_const)), fun w => ?_⟩
    rcases realWeil_cases w with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact .inl (hu u)
    · exact .inr ⟨_, hu u, (realCocycle_odd ρ z u).symm⟩

section Construction

variable (b : ℂˣ →ₜ* AnalyticDual ρ) (d : AnalyticDual ρ)

private def realCochain : C(RealWeil, AnalyticDual ρ) where
  toFun w := b w.complexPart * (if w.parity then d else 1)
  continuous_toFun := (b.continuous.comp continuous_complexPart).mul
    ((continuous_of_discreteTopology (f := fun p : Bool => if p then d else 1)).comp
      continuous_parity)

private theorem realCochain_even (u : ℂˣ) : realCochain ρ b d (ofComplex u) = b u :=
  mul_one _

private theorem realCochain_odd (u : ℂˣ) : realCochain ρ b d (ofComplex u * j) = b u * d := by
  change b (u * 1 * 1) * d = _
  rw [mul_one, mul_one]

variable (hb : ∀ u, b (star u) = σ • b u) (hd : b (-1) = d * (σ • d))

/-- Extend an equivariant complex character and a compatible value at `j`
to a continuous real Weil cocycle. -/
def realCocycle (hb : ∀ u, b (star u) = σ • b u) (hd : b (-1) = d * (σ • d)) :
    ordinaryCocycles ρ q := by
  refine ⟨realCochain ρ b d, fun w v => ?_⟩
  rcases realWeil_cases w with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
    rcases realWeil_cases v with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [← map_mul, realCochain_even, realCochain_even, realCochain_even,
      realProjection_ofComplex, one_smul, map_mul]
  · rw [← mul_assoc, ← map_mul, realCochain_odd, realCochain_even, realCochain_odd,
      realProjection_ofComplex, one_smul, map_mul, mul_assoc]
  · rw [mul_assoc, j_mul_ofComplex, ← mul_assoc, ← map_mul, realCochain_odd,
      realCochain_odd, realCochain_even, map_mul q, realProjection_ofComplex, one_mul,
      map_mul, hb]
    ac_rfl
  · rw [← mul_assoc, mul_assoc (ofComplex u) j, j_mul_ofComplex, ← mul_assoc,
      ← map_mul, mul_assoc, j_sq, ← map_mul, realCochain_even, realCochain_odd,
      realCochain_odd, map_mul q, realProjection_ofComplex, one_mul, map_mul, map_mul,
      hb, hd, smul_mul']
    ac_rfl

theorem realCocycle_ofComplex (u : ℂˣ) : (realCocycle ρ b d hb hd).val (ofComplex u) = b u :=
  realCochain_even ρ b d u

theorem realCocycle_j : (realCocycle ρ b d hb hd).val j = d := by
  change b 1 * d = d
  rw [map_one, one_mul]

end Construction

/-- A character trivial on the kernel of an abelian group homomorphism
factors through it, with the new character defined on the whole target. -/
theorem factor_complex_character {A B : Type} [CommGroup A] [CommGroup B]
    (f : A →* B) (χ : A →* ℂˣ) (h : f.ker ≤ χ.ker) :
    ∃ a : B →* ℂˣ, ∀ x, a (f x) = χ x := by
  obtain ⟨a, ha⟩ := Langlands.Topology.exists_complex_character_extension
    (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)
    (QuotientGroup.lift f.ker χ h)
  exact ⟨a, fun x => DFunLike.congr_fun ha (QuotientGroup.mk' f.ker x)⟩

/-- The image of the coboundary map at `j` is the annihilator of
the fixed sublattice. -/
theorem exists_real_coboundary (d : AnalyticDual ρ)
    (h : ∀ m, ρ σ m = m → AnalyticDual.coordinates ρ d m = 1) :
    ∃ a : AnalyticDual ρ, d = a * (σ • a⁻¹) := by
  let f : Multiplicative M →* Multiplicative M :=
    (LinearMap.id - ρ σ).toAddMonoidHom.toMultiplicative
  have hk : f.ker ≤ (AnalyticDual.character ρ d).ker := by
    intro m hm
    have hm' : m.toAdd - ρ σ m.toAdd = 0 := congrArg toAdd (MonoidHom.mem_ker.mp hm)
    exact h m.toAdd (sub_eq_zero.mp hm').symm
  obtain ⟨a, ha⟩ := factor_complex_character f (AnalyticDual.character ρ d) hk
  refine ⟨(AnalyticDual.character ρ).symm a, ?_⟩
  apply (AnalyticDual.character ρ).injective
  apply MonoidHom.ext
  intro m
  change AnalyticDual.character ρ d m =
    a m * AnalyticDual.coordinates ρ (σ • ((AnalyticDual.character ρ).symm a)⁻¹) m.toAdd
  rw [realDual_smul, ← ha]
  change a (ofAdd (m.toAdd - ρ σ m.toAdd)) = a m * (a (ofAdd (ρ σ m.toAdd)))⁻¹
  rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv]
  rfl

/-- Cocycles have the same class precisely when their restrictions agree
and their values at `j` agree on all fixed lattice elements. -/
theorem real_class_eq_iff (z' : ordinaryCocycles ρ q) :
    (∃ a : AnalyticDual ρ, ∀ w, z'.val w = a * z.val w * (q w • a⁻¹)) ↔
    realRestriction ρ z = realRestriction ρ z' ∧
      ∀ m, ρ σ m = m → AnalyticDual.coordinates ρ (z.val j) m =
        AnalyticDual.coordinates ρ (z'.val j) m := by
  constructor
  · rintro ⟨a, ha⟩
    constructor
    · apply ContinuousMonoidHom.ext
      intro u
      change z.val (ofComplex u) = z'.val (ofComplex u)
      rw [ha, realProjection_ofComplex, one_smul, mul_comm a, mul_inv_cancel_right]
    · intro m hm
      rw [ha, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, realDual_smul, hm,
        map_inv, Pi.inv_apply, mul_comm (AnalyticDual.coordinates ρ a m), mul_inv_cancel_right]
  · rintro ⟨hb, hd⟩
    obtain ⟨a, ha⟩ := exists_real_coboundary ρ (z'.val j / z.val j) (by
      intro m hm
      rw [map_div, Pi.div_apply, hd m hm, div_self'])
    have hj := div_eq_iff_eq_mul.mp ha
    refine ⟨a, fun w => ?_⟩
    rcases realWeil_cases w with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [realProjection_ofComplex, one_smul, mul_comm a, mul_inv_cancel_right]
      exact DFunLike.congr_fun hb.symm u
    · rw [realCocycle_odd, realCocycle_odd, hj, hb, map_mul, realProjection_ofComplex, one_mul]
      ac_rfl

end Langlands.Endoscopy.TorusLLC
