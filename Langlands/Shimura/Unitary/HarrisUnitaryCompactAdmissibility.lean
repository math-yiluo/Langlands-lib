import Langlands.Group.StarPolarRealization
import Langlands.Representation.Archimedean.StarPolarIsotypicIdentity
import Langlands.Representation.Unitary.FiniteIsotypicAdmissibility
import Langlands.Representation.Unitary.IsotypicPolynomialIdentityAdmissibility
import Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison
import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Compact admissibility for the Harris norm-one group -/

noncomputable section

open Matrix MeasureTheory Set Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Group.StarPolarCyclic

section Signature

variable {n : ℕ} (r : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => signatureUnit n r
local notation "U" => signatureUnitary n r

private def signatureMatrices : U →* M := (Units.coeHom M).comp (U).subtype

private theorem range_signatureMatrices : range (signatureMatrices r : U → M) =
    {a : M | a * signatureAdjoint n r a = 1} := by
  ext a
  constructor
  · rintro ⟨g, rfl⟩
    exact ((signatureAdjoint n r).mem_unitary_iff g.val).mp g.property
  · intro ha
    let u : Mˣ := ⟨a, signatureAdjoint n r a, ha, _root_.mul_eq_one_comm.mp ha⟩
    exact ⟨⟨u, ((signatureAdjoint n r).mem_unitary_iff u).mpr ha⟩, rfl⟩

private theorem signatureInverse (g : U) : J * star g.val * J = g.val⁻¹ := by
  apply Units.ext
  have h := ((signatureAdjoint n r).mem_unitary_iff g.val).mp g.property
  exact g.val.mul_right_inj.mp (h.trans (Units.mul_inv g.val).symm)

private theorem signatureUnit_sq : J * J = 1 :=
  Units.ext (signatureMatrix_sq n r)

private theorem signatureUnit_star : star J = J :=
  Units.ext (signatureMatrix_star n r)

private theorem signatureUnit_mem : J ∈ U := by
  apply ((signatureAdjoint n r).mem_unitary_iff J).mpr
  change signatureMatrix n r * (signatureMatrix n r * star (signatureMatrix n r) *
    signatureMatrix n r) = 1
  rw [signatureMatrix_star, signatureMatrix_sq, one_mul, signatureMatrix_sq]

private theorem signatureStarMem (g : U) : star g.val ∈ U := by
  have h : star g.val = J * g.val⁻¹ * J := by
    calc
      star g.val = (J * J) * star g.val * (J * J) := by rw [signatureUnit_sq r, one_mul, mul_one]
      _ = J * (J * star g.val * J) * J := by simp only [mul_assoc]
      _ = J * g.val⁻¹ * J := by rw [signatureInverse r g]
  rw [h]
  exact (U).mul_mem ((U).mul_mem (signatureUnit_mem r) ((U).inv_mem g.property)) (signatureUnit_mem r)

private theorem signatureConj_mul (a b : Mˣ) : (J * a * J) * (J * b * J) = J * (a * b) * J := by
  calc
    _ = J * a * (J * J) * b * J := by simp only [mul_assoc]
    _ = _ := by rw [signatureUnit_sq r, mul_one, mul_assoc J a b]

private theorem signaturePolar (g : U) :
    ∃ k : U, signatureMatrices r k ∈ unitaryGroup (Fin n) ℂ ∧
      (signatureMatrices r g * star (signatureMatrices r k)).PosDef := by
  let u := g.val
  let q := u * star u
  have hq : IsStrictlyPositive (q : M) := q.isUnit.isStrictlyPositive (mul_star_self_nonneg _)
  let p := hq.sqrt.isUnit.unit
  have hpval : (p : M) = CFC.sqrt (q : M) := hq.sqrt.isUnit.unit_spec
  have hp : (p : M).PosDef := hpval ▸ hq.sqrt.posDef
  have hpp : p * p = q := Units.ext (by
    change (p : M) * (p : M) = (q : M)
    rw [hpval, CFC.sqrt_mul_sqrt_self _ hq.nonneg])
  have hJq : J * q * J = q⁻¹ := by
    have hJu : J * u * J = star (u⁻¹) := by
      simpa only [star_mul, star_star, signatureUnit_star r, mul_assoc] using
        congrArg star (signatureInverse r g)
    change J * (u * star u) * J = (u * star u)⁻¹
    rw [← signatureConj_mul r, hJu, signatureInverse r g, _root_.mul_inv_rev, star_inv]
  have hJp : J * p * J = p⁻¹ := by
    apply Units.ext
    have hpos : ((J * p * J : Mˣ) : M).PosDef := by
      change ((J : M) * (p : M) * (J : M)).PosDef
      simpa only [← star_eq_conjTranspose, show star (J : M) = (J : M) from signatureMatrix_star n r] using
        hp.conjTranspose_mul_mul_same (B := (J : M)) (Matrix.mulVec_injective_of_isUnit (J).isUnit)
    have hinv : ((p⁻¹ : Mˣ) : M).PosDef := by
      rw [Matrix.coe_units_inv]
      exact hp.inv
    apply (CFC.mul_self_eq_mul_self_iff _ _ hpos.posSemidef.nonneg hinv.posSemidef.nonneg).mp
    have h : (J * p * J) * (J * p * J) = p⁻¹ * p⁻¹ := by
      rw [signatureConj_mul r, hpp, hJq, ← hpp, _root_.mul_inv_rev]
    exact congrArg Units.val h
  have hpstar : star p = p := Units.ext hp.isHermitian.star_eq
  have hpU : p ∈ U := by
    apply ((signatureAdjoint n r).mem_unitary_iff p).mpr
    have h : p * (J * star p * J) = 1 := by rw [hpstar, hJp, mul_inv_cancel]
    exact congrArg Units.val h
  let k := p⁻¹ * u
  have hkU : k ∈ U := (U).mul_mem ((U).inv_mem hpU) g.property
  have hkk : k * star k = 1 := by
    change (p⁻¹ * u) * star (p⁻¹ * u) = 1
    rw [star_mul, star_inv, hpstar, mul_assoc p⁻¹, ← mul_assoc u, ← show q = u * star u from rfl,
      ← hpp, mul_inv_cancel_right, inv_mul_cancel]
  refine ⟨⟨k, hkU⟩, Matrix.mem_unitaryGroup_iff.mpr (congrArg Units.val hkk), ?_⟩
  change ((u * star k : Mˣ) : M).PosDef
  have huk : u = p * k := by simp only [k, mul_inv_cancel_left]
  rw [huk, mul_assoc, hkk, mul_one]
  exact hp

private theorem signatureMatrices_isEmbedding : IsEmbedding (signatureMatrices r : U → M) :=
  Units.isOpenEmbedding_val.isEmbedding.comp IsEmbedding.subtypeVal

private theorem signatureMatrices_isStarPolar : IsStarPolar (range (signatureMatrices r : U → M)) where
  one_mem := ⟨1, map_one _⟩
  mul_mem := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, map_mul _ x y⟩
  isUnit := by
    rintro _ ⟨g, rfl⟩
    exact g.val.isUnit
  inv_mem := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, Matrix.coe_units_inv g.val⟩
  star_mem := by
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨star g.val, signatureStarMem r g⟩, rfl⟩
  closed := by
    rw [range_signatureMatrices]
    exact fun ha _ => closure_minimal subset_rfl
      (isClosed_eq (continuous_id.mul (signatureAdjoint n r).linear.continuous_of_finiteDimensional)
        continuous_const) ha
  polar := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨k, hk, hpos⟩ := signaturePolar r g
    exact ⟨_, ⟨k, rfl⟩, hk, hpos⟩

end Signature

section Harris

variable (n : ℕ) {I : Type*} [Fintype I] [DecidableEq I] (d : I)

local notation "G" => HarrisUnitaryGroup n I d
local notation "K" => harrisUnitaryK n I d
private def factorSignature (i : I) : ℕ := if i = d then n - 1 else n

private def harrisFactors : G ≃ₜ* (∀ i : I, signatureUnitary n (factorSignature n d i)) where
  toFun g i := ⟨ContinuousMulEquiv.piUnits g.val i,
    ((signatureAdjoint n (factorSignature n d i)).mem_unitary_iff _).mpr
      (congrFun (((harrisArchimedeanInvolution n I d).mem_unitary_iff _).mp g.property) i)⟩
  invFun x := ⟨ContinuousMulEquiv.piUnits.symm fun i => (x i).val,
    ((harrisArchimedeanInvolution n I d).mem_unitary_iff _).mpr <| funext fun i =>
      ((signatureAdjoint n (factorSignature n d i)).mem_unitary_iff _).mp (x i).property⟩
  left_inv g := by
    apply Subtype.ext
    exact ContinuousMulEquiv.piUnits.symm_apply_apply g.val
  right_inv x := by
    funext i
    apply Subtype.ext
    exact congrFun (ContinuousMulEquiv.piUnits.apply_symm_apply (fun j => (x j).val)) i
  map_mul' g h := by
    funext i
    apply Subtype.ext
    exact congrFun (map_mul (ContinuousMulEquiv.piUnits (M := fun _ : I =>
      Matrix (Fin n) (Fin n) ℂ)) g.val h.val) i
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).comp (ContinuousMulEquiv.piUnits.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (ContinuousMulEquiv.piUnits.symm.continuous.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).subtype_mk _

private def harrisBlockMatrices : G →* Matrix (Σ _ : I, Fin n) (Σ _ : I, Fin n) ℂ :=
  (blockHom (fun i : I => signatureMatrices (factorSignature n d i))).comp (harrisFactors n d).toMonoidHom

private theorem harrisBlockMatrices_isEmbedding : IsEmbedding (harrisBlockMatrices n d) :=
  (isEmbedding_blockHom _ fun i => signatureMatrices_isEmbedding (factorSignature n d i)).comp
    (harrisFactors n d).toHomeomorph.isEmbedding

private theorem harrisBlockMatrices_isStarPolar : IsStarPolar (range (harrisBlockMatrices n d)) := by
  change IsStarPolar (range (blockHom (fun i : I => signatureMatrices (factorSignature n d i)) ∘
    (harrisFactors n d : G → ∀ i : I, signatureUnitary n (factorSignature n d i))))
  rw [(harrisFactors n d).surjective.range_comp]
  exact isStarPolar_range_blockHom _ fun i => signatureMatrices_isStarPolar (factorSignature n d i)

private theorem harrisBlockMatrices_unitaryPreimage : unitaryPreimage (harrisBlockMatrices n d) = K := by
  ext g
  rw [mem_unitaryPreimage, ← harrisUnitaryCompact_eq, mem_harrisUnitaryCompact_iff,
    Matrix.mem_unitaryGroup_iff]
  change (blockDiagonal' g.val.val) * star (blockDiagonal' g.val.val) = 1 ↔ _
  rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose,
    ← blockDiagonal'_mul, ← blockDiagonal'_one, blockDiagonal'_inj, funext_iff]
  rfl

/-- A strongly continuous irreducible unitary representation of the Harris norm-one group
is admissible for its norm-one compact subgroup. -/
theorem harrisUnitary_isAdmissible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : G →* (H →L[ℂ] H))
    (hinner : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hcont : ∀ x, Continuous fun g => π g x) (hirr : IsTopologicallyIrreducible π) :
    Archimedean.IsAdmissible π K := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup (d := d)
  have : SecondCountableTopology (Matrix (Σ _ : I, Fin n) (Σ _ : I, Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology ((Σ _ : I, Fin n) → (Σ _ : I, Fin n) → ℂ))
  have : SecondCountableTopology G := (harrisBlockMatrices_isEmbedding n d).secondCountableTopology
  let μ : Measure G := Measure.haar
  have hpi := (hasIsotypicPolynomialIdentities_of_isStarPolar (harrisBlockMatrices n d)
    (harrisBlockMatrices_isEmbedding n d) (harrisBlockMatrices_isStarPolar n d)).2 μ
  rw [harrisBlockMatrices_unitaryPreimage] at hpi
  apply finiteIsotypicAdmissibility π K hinner hcont
  exact IsotypicOccurrence.isotypicPolynomialIdentityAdmissibility μ K hpi π hinner hcont hirr

end Harris

end Langlands.Shimura
