import Langlands.Correspondence.Laumon.LocalTermsInputs
import Langlands.Correspondence.Laumon.PlaceCompletionProof
import WeilConjectures.AlgebraicGeometry.CurveCoverBase
import WeilConjectures.AlgebraicGeometry.Curve.ClosedPoint
import WeilConjectures.AlgebraicGeometry.Regular
import WeilConjectures.PointCount
import WeilConjectures.WeilSheaf.BoundaryStrictHenselization
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.FiniteType

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option synthInstance.maxHeartbeats 400000 in
/-- **Completion choices at a point with a Dedekind affine chart.** Let `C` be an integral scheme
whose function field has positive characteristic, `z` a point with finite residue field and `W`
an affine open containing `z` whose ring of sections is a Dedekind domain, such that the prime of
`z` in `Γ(C, W)` is nonzero. Then there is a `PointCompletionChoice` at `z` with chart `W`. -/
theorem nonempty_pointCompletionChoice_of_isDedekindDomain (C : Scheme.{u}) [IsIntegral C]
    (z : C) (W : C.Opens) (hW : IsAffineOpen W) (hzW : z ∈ W) [IsDedekindDomain Γ(C, W)]
    (hp : (hW.primeIdealOf ⟨z, hzW⟩).asIdeal ≠ ⊥) (hfin : z ∈ C.finitePoints)
    (hchar : ringChar C.functionField ≠ 0) : Nonempty (PointCompletionChoice C z) := by
  have : Nonempty W := ⟨⟨z, hzW⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen C W hW
  have hfinq := hW.finite_quotient_primeIdealOf ⟨z, hfin⟩ hzW
  have := hW.isMaximal_primeIdealOf ⟨z, hfin⟩ hzW
  have hker : RingHom.ker (algebraMap Γ(C, W)
      (integralClosure Γ(C, W) (SeparableClosure C.functionField))) ≤
        (hW.primeIdealOf ⟨z, hzW⟩).asIdeal := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have h1 : algebraMap Γ(C, W) (SeparableClosure C.functionField) x = 0 := by
      rw [IsScalarTower.algebraMap_apply Γ(C, W)
        (integralClosure Γ(C, W) (SeparableClosure C.functionField)), hx, map_zero]
    rw [IsScalarTower.algebraMap_apply Γ(C, W) C.functionField, map_eq_zero_iff _
      (algebraMap C.functionField (SeparableClosure C.functionField)).injective,
      map_eq_zero_iff _ (IsFractionRing.injective Γ(C, W) C.functionField)] at h1
    rw [h1]
    exact Ideal.zero_mem _
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosure Γ(C, W) (SeparableClosure C.functionField)) _ hker
  obtain ⟨κ, hκ, hκf, ι₀, ι, φ, hd, hι, hφ, hint, -⟩ :=
    placeCompletion Γ(C, W) C.functionField (SeparableClosure C.functionField)
      (hW.primeIdealOf ⟨z, hzW⟩).asIdeal hp hfinq hchar Q hQ
  exact ⟨⟨W, hW, hzW, Q, hQmax, hQ, ⟨κ, ι₀, ι, φ, hd, hι, hφ, hint⟩⟩⟩

/-- **Affine charts of smooth curves are Dedekind.** On an integral scheme smooth of relative
dimension one and locally of finite type over a field, the ring of sections over a nonempty
affine open is a Dedekind domain. -/
theorem isDedekindDomain_of_smoothOfRelativeDimension_one {k : Type u} [Field k]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsIntegral X.left] {W : X.left.Opens} [Nonempty W] (hW : IsAffineOpen W) :
    IsDedekindDomain Γ(X.left, W) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hdimX : topologicalKrullDim X.left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension X.hom 1
  have hdimW : ringKrullDim Γ(X.left, W) ≤ 1 := by
    rw [← hW.topologicalKrullDim_eq]
    exact (topologicalKrullDim_subspace_le _ _).trans hdimX
  exact isDedekindDomain_of_isAffineOpen_of_isIntegrallyClosed_stalk hW
    (isIntegrallyClosed_stalk_of_smooth X.hom hdimX) hdimW

/-- On an integral scheme smooth of relative dimension one and locally of finite type over a
finite field, the prime ideal of a point with finite residue field in the ring of sections of an
affine open containing it is nonzero: the point is closed, so its local ring has dimension one
and the point is not the generic point. -/
theorem primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one {k : Type u} [Field k] [Finite k]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsIntegral X.left] {z : X.left} (hz : z ∈ X.left.finitePoints) {W : X.left.Opens}
    (hW : IsAffineOpen W) (hzW : z ∈ W) : (hW.primeIdealOf ⟨z, hzW⟩).asIdeal ≠ ⊥ := by
  have : Nonempty W := ⟨⟨z, hzW⟩⟩
  have hcl : IsClosed ({z} : Set X.left) := by
    have h := X.hom.finitePoints_eq_closedPoints
    rw [h] at hz
    exact hz
  intro hbot
  have hgen : (genericPoint X.left) ∈ W :=
    ((genericPoint_spec X.left).mem_open_set_iff W.isOpen).mpr ⟨z, trivial, hzW⟩
  have h1 := hW.primeIdealOf_genericPoint
  rw [genericPoint_eq_bot_of_affine] at h1
  have h2 : hW.primeIdealOf ⟨z, hzW⟩ = hW.primeIdealOf ⟨genericPoint X.left, hgen⟩ := by
    rw [h1]
    ext1
    exact hbot
  have hη : z = genericPoint X.left := by
    have := congrArg hW.fromSpec h2
    rwa [hW.fromSpec_primeIdealOf, hW.fromSpec_primeIdealOf] at this
  have h3 := ringKrullDim_stalk_eq_one_of_smoothOfRelativeDimension_one X.hom hcl
  rw [hη] at h3
  have h4 : ringKrullDim X.left.functionField = 0 := ringKrullDim_eq_zero_of_field _
  have h5 : ringKrullDim (X.left.presheaf.stalk (genericPoint X.left)) = 0 := h4
  rw [h5] at h3
  exact zero_ne_one h3

set_option synthInstance.maxHeartbeats 400000 in
/-- **Completion choices exist at closed points of smooth curves over finite fields.** On an
integral scheme smooth of relative dimension one and locally of finite type over a finite field,
every point with finite residue field has a `PointCompletionChoice`. -/
theorem nonempty_pointCompletionChoice {k : Type u} [Field k] [Finite k]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsIntegral X.left] (z : X.left) (hz : z ∈ X.left.finitePoints) :
    Nonempty (PointCompletionChoice X.left z) := by
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) trivial
  have : Nonempty W := ⟨⟨z, hzW⟩⟩
  have : IsDedekindDomain Γ(X.left, W) := isDedekindDomain_of_smoothOfRelativeDimension_one X hW
  refine nonempty_pointCompletionChoice_of_isDedekindDomain X.left z W hW hzW
    (primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one X hz hW hzW) hz ?_
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨z, trivial⟩⟩
  let f : k →+* X.left.functionField := (X.left.germToFunctionField ⊤).hom.comp
    (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have := charP_of_injective_ringHom f.injective (ringChar k)
  rw [ringChar.eq X.left.functionField (ringChar k)]
  exact CharP.ringChar_ne_zero_of_finite k

/-- **Existence of completion choices** (`PointCompletionChoiceExistenceStatement`). -/
theorem pointCompletionChoiceExistence : PointCompletionChoiceExistenceStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ _ z hz
  exact nonempty_pointCompletionChoice X z hz

end Langlands.Henniart.Laumon
