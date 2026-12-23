import Langlands.Endoscopy.Cover.FiniteDescent
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure

/-! # A common finite Galois splitting field of two tori inside a separable closure

Proof of `CommonSplittingFieldStatement`. Each torus splits over some abstract finite Galois
extension of `F` (`torusFiniteGaloisSplitting`); that extension embeds into the separable
closure `K`, and its image is a finite Galois intermediate field. The compositum of the two
images is finite and Galois, and splitting is inherited along every `F`-algebra map of fields.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme

universe u

namespace CommonSplittingField

/-- A torus over `F` split over a field `L` is split over every field `E` that receives an
`F`-algebra map `φ : L → E`: the base change to `E` is the base change to `L` followed by the
base change along `Spec φ`. -/
theorem isSplitTorus_of_algHom {F L E : Type u} [Field F] [Field L] [Field E] [Algebra F L]
    [Algebra F E] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)
    (φ : L →ₐ[F] E) :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp := by
  let c : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of L) :=
    Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hc : c ≫ algebraBaseMap F L = algebraBaseMap F E := by
    simp only [c, algebraBaseMap, ← Spec.map_comp]
    congr 1
    ext x
    exact φ.commutes x
  rw [← hc]
  exact IsSplitTorus.of_iso
    (GroupScheme.baseChangeCompIso (algebraBaseMap F L) c T.toGrp) (h.baseChange c)

/-- A torus over `F` splits over a finite Galois intermediate field of a separable closure. -/
theorem exists_intermediateField {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ IsGalois F E ∧
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨L, _, _, _, _, hL⟩ := torusFiniteGaloisSplitting F T.toGrp hT
  let φ : L →ₐ[F] K := IsSepClosed.lift
  let e : L ≃ₐ[F] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  refine ⟨φ.fieldRange, LinearEquiv.finiteDimensional e.toLinearEquiv, IsGalois.of_algEquiv e,
    isSplitTorus_of_algHom T hL e.toAlgHom⟩

end CommonSplittingField

open CommonSplittingField in
/-- Two tori over `F` split over a common finite Galois intermediate field of a separable
closure `K`, and splitting over an intermediate field persists over every larger one. -/
theorem commonSplittingField : CommonSplittingFieldStatement.{u} := by
  intro F K _ _ _ _ T T' hT hT'
  refine ⟨?_, fun E E' hEE' h => isSplitTorus_of_algHom T h (IntermediateField.inclusion hEE')⟩
  obtain ⟨E₁, _, _, h₁⟩ := exists_intermediateField (K := K) T hT
  obtain ⟨E₂, _, _, h₂⟩ := exists_intermediateField (K := K) T' hT'
  have : IsGalois F ↥(E₁ ⊔ E₂) := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  exact ⟨E₁ ⊔ E₂, inferInstance, this,
    isSplitTorus_of_algHom T h₁ (IntermediateField.inclusion le_sup_left),
    isSplitTorus_of_algHom T' h₂ (IntermediateField.inclusion le_sup_right)⟩

end Langlands.Endoscopy.Cover
