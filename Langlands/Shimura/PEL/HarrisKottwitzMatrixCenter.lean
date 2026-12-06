import Langlands.Shimura.PEL.HarrisKottwitzProductCentralCover
import Langlands.Shimura.Unitary.SignatureDetOneLie
import Mathlib.Data.Matrix.Basis

/-! # The matrix centres of the Harris signature groups -/

noncomputable section

open LieAlgebra.SpecialLinear
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ} (r : ℕ)

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => signatureUnitary n r
local notation "S" => signatureDetOne n r

local instance signatureUnitaryCenterNormedAlgebraReal : NormedAlgebra ℝ Mat :=
  NormedAlgebra.restrictScalars ℝ ℂ Mat

private theorem commute_signatureDetOneLie_of_mem_center {g : U}
    (hg : g ∈ Subgroup.center U) (X : signatureDetOneLie n r) :
    Commute X.val g.val.val := by
  let γ := fun t => (signatureDetOneLieCurve r X t).val.val.val
  have hγ : HasDerivAt γ X.val 0 := hasDerivAt_signatureDetOneLieCurve_matrix r X
  have h (t : ℝ) : γ t * g.val.val = g.val.val * γ t :=
    congrArg (fun u : U => u.val.val)
      ((Subgroup.mem_center_iff.mp hg) (signatureDetOneLieCurve r X t).val)
  exact (hγ.mul_const g.val.val).unique
    ((hγ.const_mul g.val.val).congr_of_eventuallyEq (Filter.Eventually.of_forall h))

private theorem commute_specialLinear_of_mem_center {g : U}
    (hg : g ∈ Subgroup.center U) (X : sl (Fin n) ℂ) :
    Commute X.val g.val.val := by
  obtain ⟨Y, Z, hYZ⟩ := exists_signatureDetOneLie_complexDirections r X
  rw [← hYZ]
  exact (commute_signatureDetOneLie_of_mem_center r hg Y).add_left
    ((commute_signatureDetOneLie_of_mem_center r hg Z).smul_left Complex.I)

/-- Every central point of a signature unitary group is a scalar circle matrix. -/
theorem exists_signatureCircleScalar_eq_of_mem_center (hn : 0 < n)
    {g : U} (hg : g ∈ Subgroup.center U) :
    ∃ z : Circle, signatureCircleScalar n r z = g := by
  have hc : g.val.val ∈ Set.range (Matrix.scalar (Fin n)) := by
    apply Matrix.mem_range_scalar_of_commute_single
    intro i j hij
    exact commute_specialLinear_of_mem_center r hg
      ⟨Matrix.single i j 1, Matrix.trace_single_eq_of_ne i j 1 hij⟩
  obtain ⟨w, hw⟩ := hc
  have hu := ((signatureAdjoint n r).mem_unitary_iff g.val).mp g.property
  change g.val.val * signatureAdjoint n r g.val.val = 1 at hu
  rw [← hw, Matrix.scalar_apply, signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal] at hu
  let j : Fin n := ⟨0, hn⟩
  have hj := congrArg (fun A : Mat => A j j) hu
  have hnormSq : Complex.normSq w = 1 := by
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hj
    change w * starRingEnd ℂ w = 1 at hj
    rw [Complex.mul_conj] at hj
    exact_mod_cast hj
  have hnorm : ‖w‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hnormSq
    nlinarith [norm_nonneg w]
  let z : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hnorm⟩
  exact ⟨z, Subtype.ext (Units.ext hw)⟩

theorem signatureCircleScalar_injective (hn : 0 < n) :
    Function.Injective (signatureCircleScalar n r) := by
  intro z w h
  let j : Fin n := ⟨0, hn⟩
  have hj := congrArg (fun u : U => u.val.val j j) h
  apply Circle.ext
  change (Matrix.diagonal (fun _ : Fin n => (z : ℂ))) j j =
    (Matrix.diagonal (fun _ : Fin n => (w : ℂ))) j j at hj
  simpa only [Matrix.diagonal_apply_eq] using hj

theorem signatureDetOneScalar_mem_center (z : Circle) (hz : z ^ n = 1) :
    signatureDetOneScalar n r z hz ∈ Subgroup.center S :=
  Subgroup.mem_center_iff.mpr fun s =>
    Subtype.ext (signatureCircleScalar_commute n r z s.val).eq.symm

/-- The centre of a determinant-one signature group consists of its scalar roots. -/
theorem exists_signatureDetOneScalar_eq_of_mem_center (hn : 0 < n)
    {s : S} (hs : s ∈ Subgroup.center S) :
    ∃ (z : Circle) (hz : z ^ n = 1), signatureDetOneScalar n r z hz = s := by
  have hU : s.val ∈ Subgroup.center U := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨⟨z, t⟩, rfl⟩ := signatureUnitaryCentralCover_surjective n r hn g
    have ht : t.val * s.val = s.val * t.val :=
      congrArg Subtype.val ((Subgroup.mem_center_iff.mp hs) t)
    rw [signatureUnitaryCentralCover_apply, mul_assoc, ht, ← mul_assoc,
      (signatureCircleScalar_commute n r z s.val).eq, mul_assoc]
  obtain ⟨z, hz⟩ := exists_signatureCircleScalar_eq_of_mem_center r hn hU
  have hroot : z ^ n = 1 := by
    rw [← signatureDeterminant_circleScalar n r, hz]
    exact MonoidHom.mem_ker.mp s.property
  exact ⟨z, hroot, Subtype.ext hz⟩

namespace KottwitzReal

variable {I : Type*} [DecidableEq I] (d : I)

set_option quotPrecheck false in
local notation "G" => ↥(harrisArchimedeanInvolution n I d).unitary

/-- The actual centre of the Harris matrix group is the image of its scalar-circle product. -/
theorem exists_harrisSignatureCircleScalar_eq_of_mem_center (hn : 0 < n)
    {g : G} (hg : g ∈ Subgroup.center G) :
    ∃ z : I → Circle, harrisSignatureCircleScalar n d z = g := by
  let e := harrisSignatureProductEquiv n d
  have h (i : I) : e g i ∈ Subgroup.center (signatureUnitary n (harrisPositiveRank n d i)) := by
    apply Subgroup.mem_center_iff.mpr
    intro u
    let v := e.symm (Pi.mulSingle (M := fun j => signatureUnitary n (harrisPositiveRank n d j)) i u)
    have hv : e v i = u := by simp [v]
    have hc := congrArg (fun x : G => e x i) ((Subgroup.mem_center_iff.mp hg) v)
    simpa only [map_mul, Pi.mul_apply, hv] using hc
  choose z hz using fun i =>
    exists_signatureCircleScalar_eq_of_mem_center (harrisPositiveRank n d i) hn (h i)
  refine ⟨z, e.injective (funext fun i => ?_)⟩
  rw [show e (harrisSignatureCircleScalar n d z) i =
    signatureCircleScalar n (harrisPositiveRank n d i) (z i) from
      harrisSignatureCircleScalar_component n d z i]
  exact hz i

/-- The centre of the Harris matrix group, parametrized by its scalar circles. -/
def harrisSignatureCenterEquiv (hn : 0 < n) : (I → Circle) ≃* Subgroup.center G :=
  MulEquiv.ofBijective ((harrisSignatureCircleScalar n d).codRestrict _
      fun z => Subgroup.mem_center_iff.mpr fun g => (harrisSignatureCircleScalar_commute n d z g).symm)
    ⟨fun z w h => funext fun i => by
        have hi := congrArg (fun g : Subgroup.center G => harrisSignatureProductEquiv n d g.val i) h
        change harrisSignatureProductEquiv n d (harrisSignatureCircleScalar n d z) i =
          harrisSignatureProductEquiv n d (harrisSignatureCircleScalar n d w) i at hi
        rw [harrisSignatureCircleScalar_component, harrisSignatureCircleScalar_component] at hi
        exact signatureCircleScalar_injective (harrisPositiveRank n d i) hn hi,
      fun g => by
        obtain ⟨z, hz⟩ := exists_harrisSignatureCircleScalar_eq_of_mem_center d hn g.property
        exact ⟨z, Subtype.ext hz⟩⟩

@[simp] theorem harrisSignatureCenterEquiv_val (hn : 0 < n) (z : I → Circle) :
    (harrisSignatureCenterEquiv d hn z).val = harrisSignatureCircleScalar n d z := rfl

end KottwitzReal

end Langlands.Shimura
