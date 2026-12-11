import Langlands.Group.StarPolarRealization
import Langlands.Representation.Archimedean.StarPolarIsotypicIdentity
import Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison
import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry

/-! # Isotypic polynomial identities for the Harris unitary group -/

noncomputable section

open Matrix MeasureTheory Topology
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Langlands.Group.StarPolarCyclic

set_option autoImplicit false

namespace Langlands.Shimura

section Signature

variable {n r : ℕ}

local notation "B" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => signatureMatrix n r

private def signatureConj (n r : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  Unitary.conjStarAlgAut ℝ _ ⟨signatureMatrix n r, by
    rw [Unitary.mem_iff, signatureMatrix_star, signatureMatrix_sq]
    exact ⟨rfl, rfl⟩⟩

private theorem signatureConj_apply (x : B) : signatureConj n r x = J * x * J := by
  rw [signatureConj, Unitary.conjStarAlgAut_apply]
  change _ * _ * star (signatureMatrix n r) = _
  rw [signatureMatrix_star]

private theorem signatureUnitary_condition (a : Bˣ) :
    a ∈ signatureUnitary n r ↔ (a : B) * signatureConj n r (star (a : B)) = 1 := by
  rw [signatureConj_apply]
  exact (signatureAdjoint n r).mem_unitary_iff a

private theorem signatureConj_star_of_mem {a : Bˣ} (ha : a ∈ signatureUnitary n r) :
    signatureConj n r (star (a : B)) = (↑a⁻¹ : B) :=
  a.isUnit.mul_left_cancel ((signatureUnitary_condition a).mp ha |>.trans (Units.mul_inv a).symm)

private theorem signatureConj_of_mem {a : Bˣ} (ha : a ∈ signatureUnitary n r) :
    signatureConj n r (a : B) = star (↑a⁻¹ : B) := by
  simpa only [← map_star, star_star] using congrArg star (signatureConj_star_of_mem ha)

private theorem star_mem_signatureUnitary {a : Bˣ} (ha : a ∈ signatureUnitary n r) :
    star a ∈ signatureUnitary n r := by
  rw [signatureUnitary_condition, Units.coe_star, star_star, signatureConj_of_mem ha]
  rw [← star_mul, Units.inv_mul, star_one]

/-- The left positive factor of a signature-unitary matrix still preserves the form. -/
private theorem signatureUnitary_polar (a : Bˣ) (ha : a ∈ signatureUnitary n r) :
    ∃ k : Bˣ, k ∈ signatureUnitary n r ∧ (k : B) ∈ unitaryGroup (Fin n) ℂ ∧
      ((a : B) * star (k : B)).PosDef := by
  let q := a * star a
  have hq : IsStrictlyPositive (q : B) :=
    q.isUnit.isStrictlyPositive (mul_star_self_nonneg (a : B))
  let p := (CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hq).unit
  have hp_nonneg : (0 : B) ≤ p := CFC.sqrt_nonneg (q : B)
  have hp_sa : star (p : B) = p := hp_nonneg.isSelfAdjoint.star_eq
  have hpp : p * p = q := Units.ext (CFC.sqrt_mul_sqrt_self _ hq.nonneg)
  have hθq : signatureConj n r (q : B) = (↑q⁻¹ : B) := by
    change signatureConj n r ((a : B) * star (a : B)) = (((a * star a)⁻¹ : Bˣ) : B)
    rw [map_mul, signatureConj_of_mem ha, signatureConj_star_of_mem ha,
      _root_.mul_inv_rev, ← star_inv, Units.val_mul, Units.coe_star]
  have hθp_nonneg : (0 : B) ≤ signatureConj n r (p : B) := by
    rw [signatureConj_apply]
    have h := hp_nonneg.posSemidef.conjTranspose_mul_mul_same J
    rw [← star_eq_conjTranspose, signatureMatrix_star] at h
    exact h.nonneg
  have hθp_sq : signatureConj n r (p : B) ^ 2 = (↑p⁻¹ : B) ^ 2 := by
    calc
      _ = signatureConj n r ((p * p : Bˣ) : B) := by rw [pow_two, Units.val_mul, map_mul]
      _ = (↑q⁻¹ : B) := by rw [hpp, hθq]
      _ = _ := by rw [← hpp, _root_.mul_inv_rev, Units.val_mul, pow_two]
  have hθp : signatureConj n r (p : B) = (↑p⁻¹ : B) := by
    have h := congrArg CFC.sqrt hθp_sq
    rwa [CFC.sqrt_sq _ hθp_nonneg, CFC.sqrt_sq _ (CFC.inv_nonneg_of_nonneg p hp_nonneg)] at h
  have hp : p ∈ signatureUnitary n r := by
    rw [signatureUnitary_condition, hp_sa, hθp, Units.mul_inv]
  let k := p⁻¹ * a
  have hpk : p * k = a := by simp [k]
  have hpsa : star p = p := Units.ext hp_sa
  have hkk : k * star k = 1 := by
    simp only [k, star_mul, star_inv, hpsa, mul_assoc (p⁻¹)]
    rw [← mul_assoc a, ← show p * p = a * star a from hpp]
    simp
  refine ⟨k, (signatureUnitary n r).mul_mem ((signatureUnitary n r).inv_mem hp) ha,
    mem_unitaryGroup_iff.mpr (congrArg Units.val hkk), ?_⟩
  have heq : a * star k = p := by rw [← hpk, mul_assoc, hkk, mul_one]
  change ((a * star k).val).PosDef
  rw [heq]
  exact (p.isUnit.isStrictlyPositive hp_nonneg).posDef

private def signatureMatrixHom (n r : ℕ) : signatureUnitary n r →* Matrix (Fin n) (Fin n) ℂ :=
  (Units.coeHom _).comp (signatureUnitary n r).subtype

private theorem isEmbedding_signatureMatrixHom (n r : ℕ) :
    IsEmbedding (signatureMatrixHom n r) :=
  Units.isOpenEmbedding_val.isEmbedding.comp IsEmbedding.subtypeVal

private theorem isStarPolar_signatureMatrixHom (n r : ℕ) :
    IsStarPolar (Set.range (signatureMatrixHom n r)) where
  one_mem := ⟨1, map_one _⟩
  mul_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, map_mul _ _ _⟩
  isUnit := by rintro _ ⟨a, rfl⟩; exact a.val.isUnit
  inv_mem := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a⁻¹, (Matrix.inv_eq_right_inv ?_).symm⟩
    exact Units.mul_inv a.val
  star_mem := by
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨star a.val, star_mem_signatureUnitary a.property⟩, rfl⟩
  closed := by
    intro a ha hu
    have hclosed : IsClosed {x : Matrix (Fin n) (Fin n) ℂ |
        x * signatureConj n r (star x) = 1} := by
      simp only [signatureConj_apply]
      exact isClosed_eq (continuous_id.mul ((continuous_const.mul continuous_star).mul
        continuous_const)) continuous_const
    have hle : Set.range (signatureMatrixHom n r) ⊆
        {x : Matrix (Fin n) (Fin n) ℂ | x * signatureConj n r (star x) = 1} := by
      rintro _ ⟨b, rfl⟩
      exact (signatureUnitary_condition b.val).mp b.property
    obtain ⟨a, rfl⟩ := hu
    exact ⟨⟨a, (signatureUnitary_condition a).mpr (closure_minimal hle hclosed ha)⟩, rfl⟩
  polar := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨k, hk, hku, hpos⟩ := signatureUnitary_polar a.val a.property
    exact ⟨k, ⟨⟨k, hk⟩, rfl⟩, hku, hpos⟩

end Signature

section Harris

universe uE

variable (n : ℕ) (I : Type) [DecidableEq I] (d : I)

local notation "G" => HarrisUnitaryGroup n I d
local notation "K" => harrisUnitaryK n I d
local notation "σ" => harrisArchimedeanInvolution n I d

private def harrisRank (i : I) := if i = d then n - 1 else n

local notation "rAt" => harrisRank n I d

private def harrisComponents : G →* (∀ i : I, signatureUnitary n (rAt i)) where
  toFun g i := ⟨MulEquiv.piUnits g.val i,
    ((signatureAdjoint n (rAt i)).mem_unitary_iff _).mpr
      (congrFun (((σ).mem_unitary_iff g.val).mp g.property) i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem harrisComponents_surjective : Function.Surjective (harrisComponents n I d) := by
  intro a
  let g := MulEquiv.piUnits.symm fun i => (a i).val
  have hg : g ∈ (σ).unitary := ((σ).mem_unitary_iff g).mpr (funext fun i =>
    ((signatureAdjoint n (rAt i)).mem_unitary_iff _).mp (a i).property)
  exact ⟨⟨g, hg⟩, rfl⟩

private theorem isEmbedding_harrisComponents : IsEmbedding (harrisComponents n I d) := by
  let e := ContinuousMulEquiv.piUnits (M := fun _ : I => Matrix (Fin n) (Fin n) ℂ)
  have hcont : Continuous (harrisComponents n I d) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp
      (e.continuous.comp continuous_subtype_val)).subtype_mk _
  apply IsEmbedding.of_comp hcont (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i))
  exact e.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal

variable [Fintype I]

private def harrisBlockHom : G →* Matrix (Σ _ : I, Fin n) (Σ _ : I, Fin n) ℂ :=
  (blockHom fun i => signatureMatrixHom n (rAt i)).comp (harrisComponents n I d)

private theorem isEmbedding_harrisBlockHom : IsEmbedding (harrisBlockHom n I d) :=
  (isEmbedding_blockHom _ fun i => isEmbedding_signatureMatrixHom n (rAt i)).comp
    (isEmbedding_harrisComponents n I d)

private theorem isStarPolar_harrisBlockHom : IsStarPolar (Set.range (harrisBlockHom n I d)) := by
  have heq : Set.range (harrisBlockHom n I d) =
      Set.range (blockHom fun i => signatureMatrixHom n (rAt i)) := by
    rw [harrisBlockHom, MonoidHom.coe_comp, (harrisComponents_surjective n I d).range_comp]
  rw [heq]
  exact isStarPolar_range_blockHom _ fun i => isStarPolar_signatureMatrixHom n (rAt i)

private theorem unitaryPreimage_harrisBlockHom :
    Archimedean.unitaryPreimage (harrisBlockHom n I d) = K := by
  ext g
  rw [← harrisUnitaryCompact_eq, mem_harrisUnitaryCompact_iff, Archimedean.mem_unitaryPreimage]
  change blockDiagonal' (fun i => g.val.val i) ∈ unitaryGroup _ ℂ ↔ _
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiagonal'_conjTranspose,
    ← blockDiagonal'_mul, ← blockDiagonal'_one]
  constructor
  · intro h i
    exact congrFun (blockDiagonal'_injective h) i
  · intro h
    exact congrArg blockDiagonal' (funext h)

local instance harrisUnitaryIsotypicMeasurableSpace : MeasurableSpace G := borel G
local instance harrisUnitaryIsotypicBorelSpace : BorelSpace G := ⟨rfl⟩

/-- The Harris compact subgroup has isotypic polynomial identities in the norm-one group. -/
def HarrisUnitaryIsotypicIdentityStatement : Prop :=
  have := ‹Fintype I›;
  ∀ μ : Measure G, Analysis.HasIsotypicPolynomialIdentities.{uE} μ K

/-- Apply the matrix criterion to the block-diagonal realization of the signature factors. -/
theorem harrisUnitaryIsotypicIdentity : HarrisUnitaryIsotypicIdentityStatement.{uE} n I d := by
  intro μ
  rw [← unitaryPreimage_harrisBlockHom n I d]
  exact (Archimedean.hasIsotypicPolynomialIdentities_of_isStarPolar (harrisBlockHom n I d)
    (isEmbedding_harrisBlockHom n I d) (isStarPolar_harrisBlockHom n I d)).2 μ

end Harris

end Langlands.Shimura
