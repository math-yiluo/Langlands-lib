import Langlands.Global.AdelicCharacteristicShellIntegral
import Langlands.Global.AdelicWeakLeviInductionTests

/-! # The shell Levi function as a combination of lower truncated pairing integrands

On the shell of a standard index `J`, the normalized Levi function of a product `u * conj v` of
functions on `P_J(F) \ G(𝔸)^1` that descend from functions `f`, `g` on `G(𝔸)` is the product of
the normalized relative Levi slices of `f` and of the conjugate of `g`. Hence finite
decompositions of the two slices, with coefficients depending on the positive split point and on
`k ∈ K`, give a finite decomposition of the shell Levi function into lower truncated pairing
integrands, and polynomial bounds in the positive logarithm for the two families of coefficients
give polynomial bounds in the coroot coordinates of the split point for the products.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus InducedInnerProductIntegrable

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

private local instance shellSliceAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom

local notation "M" => fam.M J
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "e" => fam.relativeSplitCoordinatesEquiv J
local notation "ΓP" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "Y" => LeftCosetSpace ΓP
local notation "qM" => LeftCosetSpace.mk (rationalNormOneSubgroup F M)
local notation "Z" => intrinsicSubgroup F (fam.A J)
local notation "pt" => positivePointMap F M (fam.A J) (fam.a J)
local notation "low" => fam.intrinsicStandardFamily J

/-- The half-modulus is real, so it is its own conjugate. -/
theorem star_halfModulus (x : AdelicGroupPoints F (fam.P J)) :
    starRingEnd ℂ (fam.halfModulus J x) = fam.halfModulus J x := by
  rw [halfModulus_eq_sqrt]
  exact Complex.conj_ofReal _

/-- On norm-one Levi points the normalized slice only carries the half-modulus of the split
point. -/
theorem normalizedRelativeLeviSlice_of_mem_normOne (y : X) (k : K)
    (f : AdelicGroupPoints F G → ℂ) {m : AdelicGroupPoints F M} (hm : m ∈ normOneSubgroup F M) :
    fam.normalizedRelativeLeviSlice y k f m =
      (fam.halfModulus J (fam.relativeParabolicSplitPoint J ((e).symm y)))⁻¹ *
        f (fam.relativeSplitAdelicPoint J y * map F M G (fam.l J ≫ fam.p J) m * k.val) := by
  unfold normalizedRelativeLeviSlice halfModulus
  rw [InducedInnerProductIntegrable.parameterPower_mul,
    InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne _ _ hm, mul_one]

/-- **The shell Levi function is a product of normalized slices.** If `u` and `v` on the
quotient `P_J(F) \ G(𝔸)^1` are the descents of `f` and `g` on `G(𝔸)`, then at a split point
`e⁻¹ y`, a compact point `k` and the class of a norm-one Levi point `m`, the normalized shell
Levi function of `u * conj v` is the normalized relative Levi slice of `f` at `m` times the
conjugate of that of `g`. -/
theorem normalizedCharacteristicShellLeviFunction_mk (f g : AdelicGroupPoints F G → ℂ)
    (u v : Y → ℂ)
    (hu : ∀ h : normOneSubgroup F G, u (LeftCosetSpace.mk ΓP h) = f h.val)
    (hv : ∀ h : normOneSubgroup F G, v (LeftCosetSpace.mk ΓP h) = g h.val)
    (y : X) (k : K) (m : normOneSubgroup F M) :
    fam.normalizedCharacteristicShellLeviFunction J hK (fun q => u q * starRingEnd ℂ (v q))
        ((e).symm y) k (qM m) =
      fam.normalizedRelativeLeviSlice y k f m.val *
        starRingEnd ℂ (fam.normalizedRelativeLeviSlice y k g m.val) := by
  rw [fam.normalizedRelativeLeviSlice_of_mem_normOne J y k f m.property,
    fam.normalizedRelativeLeviSlice_of_mem_normOne J y k g m.property]
  unfold normalizedCharacteristicShellLeviFunction
  rw [characteristicShellLeviCoordinates_mk, characteristicShellCoordinates_eq_mk]
  beta_reduce
  rw [hu, hv, characteristicShellRepresentative_val]
  simp only [map_mul, map_inv₀, star_halfModulus]
  rw [show fam.relativeSplitPoint J ((e).symm y) = fam.relativeSplitAdelicPoint J y from rfl]
  simp only [OneMemClass.coe_one, one_mul]
  ring

/-- The same identity at an arbitrary point `q` of the Levi quotient, through its chosen
representative `Quotient.out q`. -/
theorem normalizedCharacteristicShellLeviFunction_eq_slice (f g : AdelicGroupPoints F G → ℂ)
    (u v : Y → ℂ)
    (hu : ∀ h : normOneSubgroup F G, u (LeftCosetSpace.mk ΓP h) = f h.val)
    (hv : ∀ h : normOneSubgroup F G, v (LeftCosetSpace.mk ΓP h) = g h.val)
    (y : X) (k : K) (q : NormOneRationalQuotient F M) :
    fam.normalizedCharacteristicShellLeviFunction J hK (fun q => u q * starRingEnd ℂ (v q))
        ((e).symm y) k q =
      fam.normalizedRelativeLeviSlice y k f (Quotient.out q).val *
        starRingEnd ℂ (fam.normalizedRelativeLeviSlice y k g (Quotient.out q).val) := by
  conv_lhs => rw [← Quotient.out_eq q]
  exact fam.normalizedCharacteristicShellLeviFunction_mk J hK f g u v hu hv y k _

/-- **Finite slice decompositions give a finite decomposition of the shell Levi function.**
If the normalized relative Levi slices at the split point `0` of `f` and `g`, translated by a
positive point `z` of the split torus of `M_J`, are finite combinations
`∑ a, wf a z k * φ a m` and `∑ b, wg b z k * Φ b m` on norm-one Levi points `m`, then the
normalized shell Levi function of `u * conj v` at the split coordinates `y` is the combination,
over pairs `(a, b)`, of the lower truncated pairing integrands of `φ a` and `Φ b` (at the
central point `1`) with coefficients `wf a z k * conj (wg b z k)`, where `z` is the positive
split point with coordinates `y`. -/
theorem normalizedCharacteristicShellLeviFunction_eq_sum {Ia Ib : Type} [Fintype Ia] [Fintype Ib]
    (f g : AdelicGroupPoints F G → ℂ) (u v : Y → ℂ)
    (hu : ∀ h : normOneSubgroup F G, u (LeftCosetSpace.mk ΓP h) = f h.val)
    (hv : ∀ h : normOneSubgroup F G, v (LeftCosetSpace.mk ΓP h) = g h.val)
    (wf : Ia → Z → K → ℂ) (φ : Ia → AdelicGroupPoints F M → ℂ)
    (wg : Ib → Z → K → ℂ) (Φ : Ib → AdelicGroupPoints F M → ℂ)
    (hf : ∀ (z : Z) (k : K) (m : normOneSubgroup F M),
      fam.normalizedRelativeLeviSlice (0 : X) k f (pt z * m.val) = ∑ a, wf a z k * φ a m.val)
    (hg : ∀ (z : Z) (k : K) (m : normOneSubgroup F M),
      fam.normalizedRelativeLeviSlice (0 : X) k g (pt z * m.val) = ∑ b, wg b z k * Φ b m.val)
    (y : X) (k : K) (q : NormOneRationalQuotient F M) :
    fam.normalizedCharacteristicShellLeviFunction J hK (fun q => u q * star (v q))
        ((e).symm y) k q =
      ∑ i : Ia × Ib, wf i.1 ((e).symm y).val k * star (wg i.2 ((e).symm y).val k) *
        (low).truncatedPairingIntegrand 1 (φ i.1) (Φ i.2) q := by
  have h := fam.normalizedCharacteristicShellLeviFunction_eq_slice J hK f g u v hu hv y k q
  refine h.trans ?_
  rw [fam.normalizedRelativeLeviSlice_eq_slice_zero J y k f,
    fam.normalizedRelativeLeviSlice_eq_slice_zero J y k g, hf, hg]
  have hc (ψ : AdelicGroupPoints F M → ℂ) : (low).centralTranslate 1 ψ = ψ := by
    funext m
    change ψ (m * map F ((low).P (low).top) M ((low).p (low).top) 1) = ψ m
    rw [map_one, mul_one]
  simp only [truncatedPairingIntegrand, hc, map_sum, map_mul, Fintype.sum_prod_type,
    Finset.sum_mul_sum, starRingEnd_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

section Coefficients

variable {r : ℕ} (eA : (fam.A J).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)))

local notation "logA" => positiveLogCoordinateEquiv F (fam.A J) (ULift (Fin r)) eA

/-- The positive logarithm of the relative split point with coordinates `y` depends linearly
and continuously on `y`, so its norm is at most a constant times `‖y‖`. -/
theorem exists_norm_log_relativeSplit_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y : X, ‖(logA ((e).symm y).val).toAdd‖ ≤ A * ‖y‖ := by
  let e0 := (fam.relativeCorootHaar J).choose
  have hsymm (y : X) : (e).symm y = e0.symm (Multiplicative.ofAdd y) := rfl
  let L : X →+ (ULift (Fin r) → ℝ) :=
    { toFun := fun y => (logA ((e).symm y).val).toAdd
      map_zero' := by
        simp only [hsymm, ofAdd_zero, map_one, OneMemClass.coe_one, toAdd_one]
      map_add' := fun y₁ y₂ => by
        simp only [hsymm, ofAdd_add, map_mul, Subgroup.coe_mul, toAdd_mul] }
  have hL : Continuous L := by
    change Continuous fun y => (logA ((e).symm y).val).toAdd
    exact continuous_toAdd.comp
      ((logA).continuous.comp (continuous_subtype_val.comp (e).symm.continuous))
  let Lc := L.toRealLinearMap hL
  exact ⟨‖Lc‖, norm_nonneg _, fun y => Lc.le_opNorm y⟩

/-- **Polynomial bounds for the coefficients of the decomposition.** If the coefficients of the
two slice decompositions grow at most polynomially in the positive logarithm, uniformly for
the parameters `x ∈ B₀` on the first side, then the products
`wf x a z k * conj (wg b z k)` at the split point with coordinates `y` grow at most polynomially
in `‖y‖`, uniformly in `x ∈ B₀`, the pair `(a, b)`, `y` and `k`. -/
theorem exists_shellCoefficient_bound {Par Ia Ib : Type} (B₀ : Set Par)
    (wf : Par → Ia → Z → K → ℂ) (wg : Ib → Z → K → ℂ) (Cf Cg : ℝ) (Df Dg : ℕ) (hCf : 0 ≤ Cf)
    (hf : ∀ x ∈ B₀, ∀ a z k, ‖wf x a z k‖ ≤ Cf * (1 + ‖(logA z).toAdd‖) ^ Df)
    (hg : ∀ b z k, ‖wg b z k‖ ≤ Cg * (1 + ‖(logA z).toAdd‖) ^ Dg) :
    ∃ (Cc : ℝ) (D : ℕ), 0 ≤ Cc ∧ ∀ x ∈ B₀, ∀ (i : Ia × Ib) (y : X) (k : K),
      ‖wf x i.1 ((e).symm y).val k * star (wg i.2 ((e).symm y).val k)‖ ≤
        Cc * (1 + ‖y‖) ^ D := by
  obtain ⟨A, hA, hlog⟩ := fam.exists_norm_log_relativeSplit_le J eA
  refine ⟨Cf * max Cg 0 * (1 + A) ^ (Df + Dg), Df + Dg, by positivity, fun x hx i y k => ?_⟩
  set z := ((e).symm y).val
  have hP0 : 0 ≤ 1 + ‖(logA z).toAdd‖ := by positivity
  have hP : 1 + ‖(logA z).toAdd‖ ≤ (1 + A) * (1 + ‖y‖) := by
    nlinarith [hlog y, norm_nonneg y]
  have h1 := hf x hx i.1 z k
  have h2 : ‖wg i.2 z k‖ ≤ max Cg 0 * (1 + ‖(logA z).toAdd‖) ^ Dg :=
    (hg i.2 z k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hP0 _))
  rw [norm_mul, norm_star]
  calc ‖wf x i.1 z k‖ * ‖wg i.2 z k‖
      ≤ (Cf * (1 + ‖(logA z).toAdd‖) ^ Df) * (max Cg 0 * (1 + ‖(logA z).toAdd‖) ^ Dg) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = Cf * max Cg 0 * (1 + ‖(logA z).toAdd‖) ^ (Df + Dg) := by ring
    _ ≤ Cf * max Cg 0 * ((1 + A) * (1 + ‖y‖)) ^ (Df + Dg) := by gcongr
    _ = Cf * max Cg 0 * (1 + A) ^ (Df + Dg) * (1 + ‖y‖) ^ (Df + Dg) := by rw [mul_pow]; ring

end Coefficients

/-- **Finite slice decompositions give the decomposition and coefficient bounds of the shell
Levi function.** Let `u₀ x` and `v₀` on `P_J(F) \ G(𝔸)^1` descend from `f x` and `g` on `G(𝔸)`
for `x ∈ B₀`. Assume that for `x ∈ B₀` the normalized relative Levi slices of `f x` and `g` at
the split point `0`, translated by a positive point `z` of the split torus of `M_J`, are finite
combinations `∑ a, wf x a z k * φ x a m` and `∑ b, wg b z k * Φ b m` on norm-one Levi points
`m`, with coefficients bounded by `Cf (1 + ‖log z‖)^Df` and `Cg (1 + ‖log z‖)^Dg` in the positive
logarithm of `eA`, uniformly in `x ∈ B₀` (with `Cf ≥ 0`). Then for `x ∈ B₀` the normalized
shell Levi function of `u₀ x * conj v₀` at the split coordinates `y`, the compact point `k` and
the Levi point `q` is the combination over pairs `(a, b)` of the lower truncated pairing
integrands of `φ x a` and `Φ b` at the central point `1`, with coefficients
`wf x a z_y k * conj (wg b z_y k)` at the positive split point `z_y` with coordinates `y`, and
these coefficients are bounded by `Cc (1 + ‖y‖)^D` uniformly in `x ∈ B₀`, `(a, b)`, `y` and
`k`. -/
def ShellLeviSliceDecompositionStatement : Prop :=
  ∀ {n r : ℕ} (eA : (fam.A J).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)))
    {Ia Ib : Type} [Fintype Ia] [Fintype Ib]
    (f : (Fin n → ℝ) → AdelicGroupPoints F G → ℂ) (g : AdelicGroupPoints F G → ℂ)
    (u₀ : (Fin n → ℝ) → Y → ℂ) (v₀ : Y → ℂ) (B₀ : Set (Fin n → ℝ))
    (wf : (Fin n → ℝ) → Ia → Z → K → ℂ) (φ : (Fin n → ℝ) → Ia → AdelicGroupPoints F M → ℂ)
    (wg : Ib → Z → K → ℂ) (Φ : Ib → AdelicGroupPoints F M → ℂ) (Cf Cg : ℝ) (Df Dg : ℕ),
    0 ≤ Cf →
    (∀ x ∈ B₀, ∀ h : normOneSubgroup F G, u₀ x (LeftCosetSpace.mk ΓP h) = f x h.val) →
    (∀ h : normOneSubgroup F G, v₀ (LeftCosetSpace.mk ΓP h) = g h.val) →
    (∀ x ∈ B₀, ∀ (z : Z) (k : K) (m : normOneSubgroup F M),
      fam.normalizedRelativeLeviSlice (0 : X) k (f x) (pt z * m.val) =
        ∑ a, wf x a z k * φ x a m.val) →
    (∀ (z : Z) (k : K) (m : normOneSubgroup F M),
      fam.normalizedRelativeLeviSlice (0 : X) k g (pt z * m.val) = ∑ b, wg b z k * Φ b m.val) →
    (∀ x ∈ B₀, ∀ a (z : Z) (k : K), ‖wf x a z k‖ ≤
      Cf * (1 + ‖(positiveLogCoordinateEquiv F (fam.A J) (ULift (Fin r)) eA z).toAdd‖) ^ Df) →
    (∀ b (z : Z) (k : K), ‖wg b z k‖ ≤
      Cg * (1 + ‖(positiveLogCoordinateEquiv F (fam.A J) (ULift (Fin r)) eA z).toAdd‖) ^ Dg) →
    (∀ x ∈ B₀, ∀ (y : X) (k : K) (q : NormOneRationalQuotient F M),
      fam.normalizedCharacteristicShellLeviFunction J hK (fun q => u₀ x q * star (v₀ q))
          ((e).symm y) k q =
        ∑ i : Ia × Ib, wf x i.1 ((e).symm y).val k * star (wg i.2 ((e).symm y).val k) *
          (low).truncatedPairingIntegrand 1 (φ x i.1) (Φ i.2) q) ∧
    ∃ (Cc : ℝ) (D : ℕ), 0 ≤ Cc ∧ ∀ x ∈ B₀, ∀ (i : Ia × Ib) (y : X) (k : K),
      ‖wf x i.1 ((e).symm y).val k * star (wg i.2 ((e).symm y).val k)‖ ≤ Cc * (1 + ‖y‖) ^ D

theorem shellLeviSliceDecomposition : fam.ShellLeviSliceDecompositionStatement J hK := by
  intro n r eA Ia Ib _ _ f g u₀ v₀ B₀ wf φ wg Φ Cf Cg Df Dg hCf hu hv hf hg hwf hwg
  exact ⟨fun x hx y k q => fam.normalizedCharacteristicShellLeviFunction_eq_sum J hK (f x) g
      (u₀ x) v₀ (hu x hx) hv (wf x) (φ x) wg Φ (hf x hx) hg y k q,
    fam.exists_shellCoefficient_bound J eA B₀ wf wg Cf Cg Df Dg hCf hwf hwg⟩

end Langlands.Global.StandardParabolicFamily
