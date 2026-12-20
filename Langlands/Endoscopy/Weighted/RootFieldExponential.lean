import Langlands.Endoscopy.Weighted.RootField
import Langlands.Endoscopy.Weighted.RootFactorVariation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Exponentiation in the fields of torus characters -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField

section Signs
variable {E : Type*} [NormedField E] [CharZero E] [IsUltrametricDist E] [CompleteSpace E]
  {p : ℕ} [Fact p.Prime] {ζ x : E}
open NormedSpace

/-- On the exponential disk an equality to one requires both the finite
part to be one and the differential to vanish. -/
theorem PrimeToRoot.mul_exp_eq_one (hζ : PrimeToRoot p ζ) (hp : ‖(p : E)‖ < 1)
    (hx : x ∈ rootExpDisk p E) : ζ * exp x = 1 ↔ ζ = 1 ∧ x = 0 := by
  have he := norm_exp_sub_one_eq hp (x := x) hx
  constructor
  · intro h
    have hz : ζ = 1 := by
      by_contra hn
      have hi : ‖x‖ = 1 := by
        rw [← he, ← one_mul ‖exp x - 1‖, ← hζ.norm, ← norm_mul, mul_sub, h,
          mul_one, norm_sub_rev, hζ.norm_sub_one hp hn, hζ.norm]
      exact (not_lt_of_ge (one_le_pow₀ hi.ge (n := p - 1)))
        ((show ‖x‖ ^ (p - 1) < ‖(p : E)‖ from hx).trans hp)
    rw [hz, one_mul] at h
    exact ⟨hz, norm_eq_zero.mp (by rw [← he, h, sub_self, norm_zero])⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem PrimeToRoot.mul_exp_eq_neg_one (hζ : PrimeToRoot p ζ) (hp : ‖(p : E)‖ < 1)
    (ho : 2 < p) (hx : x ∈ rootExpDisk p E) : ζ * exp x = -1 ↔ ζ = -1 ∧ x = 0 := by
  simpa only [neg_mul, neg_eq_iff_eq_neg] using (hζ.neg ho).mul_exp_eq_one hp hx

/-- This test of regularity is independent of the auxiliary character. -/
theorem RootFactor.regular_mul_exp_iff (r : RootFactor E) (hp : ‖(p : E)‖ < 1)
    (ho : 2 < p) (hζ : PrimeToRoot p ζ) (hx : x ∈ rootExpDisk p E) :
    r.Regular (ζ * exp x) ↔ (r.active ζ → x ≠ 0) := by
  cases h : r.kind <;>
    simp only [Regular, active, h, ne_eq, sub_eq_zero, add_eq_zero_iff_eq_neg,
      hζ.mul_exp_eq_one hp hx, hζ.mul_exp_eq_neg_one hp ho hx] <;> tauto
end Signs

universe u
section Character
variable {F : Type u} [Field F] (E : Type u) [Field E] [Algebra F E]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the character on rational points as a multiplicative map
into its field of definition. -/
def rootFieldCharacter : rationalPoints T.toGrp →* torusCharacterField E T χ where
  toFun := rootFieldValue E T χ
  map_one' := by
    apply Subtype.ext
    change torusValue E T χ 1 = 1
    rw [torusValue, map_one, map_one, CocharacterDatum.characterValue_one]
    rfl
  map_mul' g h := by
    apply Subtype.ext
    change torusValue E T χ (g * h) = torusValue E T χ g * torusValue E T χ h
    unfold torusValue
    rw [map_mul, map_mul, CocharacterDatum.characterValue_mul]
    rfl

end Character

theorem primeToRoot_rootFieldValue {F : Type u} [Field F] (E : Type u) [NormedField E]
    [Algebra F E] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    {p n : ℕ} {ε : rationalPoints T.toGrp}
    (hn : ¬p ∣ n) (hε : ε ^ n = 1) : PrimeToRoot p (rootFieldValue E T χ ε) := by
  refine ⟨n, hn, ?_⟩
  change rootFieldCharacter E T χ ε ^ n = 1
  rw [← map_pow, hε, map_one]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  (E : Type u) [NormedField E] [CharZero E] [IsUltrametricDist E] [CompleteSpace E]
  [Algebra F E] [FiniteDimensional F E]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))

omit [CharZero E] [CompleteSpace E] in
/-- The character field with the restricted norm is complete. -/
theorem torusCharacterField_complete (hc : Continuous (algebraMap F E)) :
    CompleteSpace (torusCharacterField E T χ) := by
  let K := torusCharacterField E T χ
  have hcK : Continuous (algebraMap F K) := hc.subtype_mk _
  let := padicAlgebra F
  let := CharZeroLocalField.finiteDimensional F
  let := ((algebraMap F K).comp (padicEmbedding F)).toAlgebra
  have : IsScalarTower ℚ_[residueChar F] F K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional ℚ_[residueChar F] K := FiniteDimensional.trans ℚ_[residueChar F] F K
  have : ContinuousSMul ℚ_[residueChar F] K :=
    continuousSMul_of_algebraMap _ _ (hcK.comp (continuous_padicEmbedding F))
  exact FiniteDimensional.complete ℚ_[residueChar F] K

variable [IsAffineHom T.toGrp.X.hom]

/-- The strict radius and the exponential identity for a single character,
with all three conclusions in its own field of definition. -/
theorem rootField_exponential (hexp : TorusExponentialStatement.{u})
    (hc : Continuous (algebraMap F E)) (hs : IsSplitTorus (baseChanged F E T.toGrp))
    (hb : WaldspurgerGroupBound F T.toGrp)
    {X : Additive (lieKernel T.toGrp F)} {g : rationalPoints T.toGrp}
    (hX : IsTopNilpotent T.toGrp X) (hg : IsLieExponential T.toGrp X g) :
    let K := torusCharacterField E T χ
    let p := residueChar F
    ‖(p : K)‖ < 1 ∧ rootFieldDifferential E T χ X ∈ rootExpDisk p K ∧
      rootFieldValue E T χ g = NormedSpace.exp (rootFieldDifferential E T χ X) := by
  let K := torusCharacterField E T χ
  let p := residueChar F
  have := torusCharacterField_complete E T χ hc
  have : IsUltrametricDist K := IsUltrametricDist.subtype _
  obtain ⟨hp, _, _, hd, _, he⟩ := hexp F E hc T hs hb
  have hn : ‖(p : K)‖ = ‖(p : E)‖ := congrArg norm (map_natCast K.val p)
  have hpK : ‖(p : K)‖ < 1 := hn.trans_lt hp
  have hx : ‖rootFieldDifferential E T χ X‖ ^ (p - 1) < ‖(p : K)‖ := by
    rw [hn]
    exact hd X hX χ
  refine ⟨hpK, hx, ?_⟩
  apply Subtype.ext
  have h := (hasSum_root_exp hpK hx).map K.val continuous_subtype_val
  simp only [Function.comp_def, map_div₀, map_pow, map_natCast] at h
  exact ((he X g hX).mp hg χ).unique h

variable (hexp : TorusExponentialStatement.{u}) (hc : Continuous (algebraMap F E))
  (hs : IsSplitTorus (baseChanged F E T.toGrp)) (hb : WaldspurgerGroupBound F T.toGrp)
  {X : Additive (lieKernel T.toGrp F)} {g ε : rationalPoints T.toGrp}
  (hX : IsTopNilpotent T.toGrp X) (hg : IsLieExponential T.toGrp X g)
  (ho : 2 < residueChar F) {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : ε ^ n = 1)

include hexp hc hs hb hX hg ho hn hε

theorem rootField_regular_iff (r : RootFactor (torusCharacterField E T χ)) :
    r.Regular (rootFieldValue E T χ (ε * g)) ↔
      (r.active (rootFieldValue E T χ ε) → rootFieldDifferential E T χ X ≠ 0) := by
  have := torusCharacterField_complete E T χ hc
  have : IsUltrametricDist (torusCharacterField E T χ) := IsUltrametricDist.subtype _
  obtain ⟨hp, hx, he⟩ := rootField_exponential E T χ hexp hc hs hb hX hg
  have hm : rootFieldValue E T χ (ε * g) = rootFieldValue E T χ ε * rootFieldValue E T χ g :=
    map_mul (rootFieldCharacter E T χ) ε g
  rw [hm, he]
  exact r.regular_mul_exp_iff hp ho (primeToRoot_rootFieldValue E T χ hn hε) hx

/-- Factorization of the corrected explicit term on a shifted torus
exponential, allowing a different character field for each orbit. -/
theorem rootField_correctedDeltaII {I : Type*} [Fintype I]
    (α : I → characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (r : ∀ i, RootFactor (torusCharacterField E T (α i)))
    (b : ∀ i, (torusCharacterField E T (α i))ˣ) (ht : ∀ i, TameRootCharacter (r i).χ) :
    correctedDeltaII r (fun i => rootFieldValue E T (α i) (ε * g)) =
      (rootConstant r (fun i => rootFieldValue E T (α i) ε) b : ℂ) *
        rootLinearProduct r (fun i => rootFieldValue E T (α i) ε) b
          (fun i => rootFieldDifferential E T (α i) X) := by
  have h i := rootField_exponential E T (α i) hexp hc hs hb hX hg
  have : ∀ i, CompleteSpace (torusCharacterField E T (α i)) :=
    fun i => torusCharacterField_complete E T (α i) hc
  have : ∀ i, IsUltrametricDist (torusCharacterField E T (α i)) :=
    fun _ => IsUltrametricDist.subtype _
  have hm i : rootFieldValue E T (α i) (ε * g) =
      rootFieldValue E T (α i) ε * NormedSpace.exp (rootFieldDifferential E T (α i) X) := by
    rw [← (h i).2.2]
    exact map_mul (rootFieldCharacter E T (α i)) ε g
  simp_rw [hm]
  exact correctedDeltaII_factor _ _ _ _ ht (fun i => (h i).1) ho
    (fun i => primeToRoot_rootFieldValue E T (α i) hn hε) (fun i => (h i).2.1)

end Langlands.Endoscopy.Weighted
