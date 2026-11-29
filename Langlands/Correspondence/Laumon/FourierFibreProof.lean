import Langlands.Correspondence.Laumon.FourierRealization
import Langlands.Correspondence.Laumon.ArtinSchreierZero
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback
import WeilConjectures.CategoryTheory.DerivedCategory.FlatModel
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CompactlySupported
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerShriekIndependence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleShift

/-!
# The fibres of the arithmetic Fourier transform at rational points

This module proves `ArithmeticFourierFibreStatement` (Laumon 1987, (1.2.2.1)–(1.2.2.2),
pp. 141–142, and (1.2.2.9), p. 144). For a rational point `a ∈ k`, the restriction of
`FTψ(K)` to `a` is `RΓ_c(A_k̄, K ⊗ L_a)[1]` by proper base change for the compactified projection
`pr'` along `a`; the fibre kernel `L_a` is the Artin–Schreier sheaf of `a x`; and `L_0` is the unit
by the rigidification of the Artin–Schreier sheaf at the origin.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

-- Two global instances of weil-conjectures are not the ones its six operations are stated with:
-- the monoidal structure `sfbRegularAbMonoidal` on abelian sheaves and the derived category
-- instance `CompletedCoefficientPushforward.hasDerived`.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The pairing `x x'` pulled back along `x ↦ (x, a)` is the function `a x`. -/
theorem fibreInclusionHom_appTop_stdPairing (a : k) :
    (fibreInclusionHom k a).appTop (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) =
      linearFunction k a := by
  let i : affineLine k ⟶
      pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) :=
    fibreInclusionHom k a
  have h1 : i ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have h2 : i ≫ pullback.snd _ _ = (affineLine k ↘ Spec (.of k)) ≫ rationalPointHom k a :=
    pullback.lift_snd _ _ _
  change i.appTop _ = _
  rw [AffineSpace.stdPairing, Fintype.sum_unique, map_mul, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h1, h2,
    linearFunction, mul_comm, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, rationalPointHom,
    AffineSpace.homOfVector_appTop_coord]
  simp

section Kernel

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- **The fibre kernel is the Artin–Schreier sheaf of `a x`**: the pullback of the derived kernel
`Lψ(xx')` along `x ↦ (x, a)` is the Artin–Schreier sheaf of the pulled-back pairing, placed in
degree `0` (weil-conjectures' `nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback`), and
that pairing is `a x` by `fibreInclusionHom_appTop_stdPairing`. -/
theorem nonempty_fourierFibreKernel_obj_iso (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    Nonempty ((fourierFibreKernel k ℓ ψ a).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (condensedArtinSchreierSheafOf (Profinite.padicAlgClRingObj ℓ) k (affineLine k)
          (condensedFourierCharacter k ℓ ψ) (linearFunction k a))) := by
  let : (pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k))).Over
      (Spec (.of k)) :=
    ⟨pullback.fst _ _ ≫ affineLine k ↘ Spec (.of k)⟩
  let i : affineLine k ⟶
      pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) :=
    fibreInclusionHom k a
  have : i.IsOver (Spec (.of k)) := ⟨fibreInclusionHom_over k a⟩
  have h := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback
    (Profinite.padicAlgClRingObj ℓ) k i (condensedFourierCharacter k ℓ ψ)
    (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)))
  rw [show i.appTop _ = linearFunction k a from fibreInclusionHom_appTop_stdPairing k a] at h
  exact h

omit [Fintype k] [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] in
/-- The function `a x` at `a = 0` is the zero function. -/
theorem linearFunction_zero : linearFunction k 0 = 0 := by
  simp [linearFunction]

omit [Fact (ringChar k ≠ ℓ)] in
/-- The cardinality `q = p^n` of `k` is a unit in the global sections of `ℚ̲̄_ℓ`, since `p ≠ ℓ`
is. -/
theorem isUnit_card_condensed :
    IsUnit ((Fintype.card k : ℕ) : MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
  obtain ⟨n, -, hn⟩ := FiniteField.card k (ringChar k)
  rw [hn, Nat.cast_pow]
  exact (isUnit_ringChar_condensed k ℓ).pow _

/-- **The fibre kernel at the origin is the unit**: `L_0` is the Artin–Schreier sheaf of the zero
function in degree `0`, which is the unit by `condensedArtinSchreierSheafOfZeroIso`, and the
complex in degree `0` of the unit is the unit of the derived category. -/
theorem nonempty_fourierFibreKernel_zero_iso (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty (fourierFibreKernel k ℓ ψ 0 ≅ 𝟙_ _) := by
  let := (isUnit_card_condensed k ℓ).invertible
  obtain ⟨e₁⟩ := nonempty_fourierFibreKernel_obj_iso k ℓ ψ 0
  rw [linearFunction_zero] at e₁
  exact ⟨(ObjectProperty.fullyFaithfulι _).preimageIso (e₁ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (condensedArtinSchreierSheafOfZeroIso
      (Profinite.padicAlgClRingObj ℓ) k (affineLine k) (condensedFourierCharacter k ℓ ψ)) ≪≫
    DerivedCategory.singleFunctorObjUnitIso _)⟩

end Kernel

section FibreSquare

/-- The square of schemes
```
 A ---x ↦ (x, a)---> A × A'
 |                     |
 v                     v pr'
Spec k -------a------> A'
```
is cartesian: it is the base change along `a` of the cartesian square defining `A × A'`. -/
theorem isPullback_fibreInclusionHom (a : k) :
    IsPullback (fibreInclusionHom k a) (affineLine k ↘ Spec (.of k)) (affinePlane.snd k)
      (rationalPointHom k a) := by
  have hfst : fibreInclusionHom k a ≫ affinePlane.fst k = 𝟙 _ := pullback.lift_fst _ _ _
  have hsnd : fibreInclusionHom k a ≫ affinePlane.snd k =
      (affineLine k ↘ Spec (.of k)) ≫ rationalPointHom k a := pullback.lift_snd _ _ _
  have hpt : rationalPointHom k a ≫ (affineLine k ↘ Spec (.of k)) = 𝟙 _ :=
    AffineSpace.homOfVector_over _ _
  have t : IsPullback (affinePlane.fst k) (affinePlane.snd k) (affineLine k ↘ Spec (.of k))
      (affineLine k ↘ Spec (.of k)) :=
    IsPullback.of_hasPullback _ _
  refine IsPullback.of_right ?_ hsnd t
  rw [hfst, hpt]
  exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩

/-- The fibre square of `isPullback_fibreInclusionHom` in `Over (Spec k)`. -/
theorem isPullback_fourierFibreInclusion (a : k) :
    IsPullback (fourierFibreInclusion k a) (fourierLineStructure k) (fourierSecondProjection k)
      (fourierRationalPoint k a) :=
  IsPullback.of_map (Over.forget _) (by ext; exact (isPullback_fibreInclusionHom k a).w)
    (isPullback_fibreInclusionHom k a)

/-- The composite of `x ↦ (x, a)` with the first projection `pr` is the identity of `A`. -/
theorem fourierFibreInclusion_comp_fourierFirstProjection (a : k) :
    fourierFibreInclusion k a ≫ fourierFirstProjection k = 𝟙 _ := by
  ext
  exact pullback.lift_fst _ _ _

end FibreSquare

section FibreFormula

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The restriction to `A × {a}` of `pr^*K ⊗ Lψ(xx')` is `K ⊗ L_a`, naturally in `K`: pullback
along `x ↦ (x, a)` is monoidal, and its composite with `pr^*` is the identity. -/
def fourierFibreProjectionIso (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierFirstProjection k) ⋙
        tensorRight (arithmeticFourierKernel k ℓ ψ) ⋙
        boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierFibreInclusion k a) ≅
      tensorRight (fourierFibreKernel k ℓ ψ a) :=
  Functor.isoWhiskerLeft _ (Functor.Monoidal.commTensorRight
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
        (fourierFibreInclusion k a)) (arithmeticFourierKernel k ℓ ψ)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierFibreInclusion k a) (fourierFirstProjection k)).symm ≪≫
        eqToIso (congrArg (fun f ↦ boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f)
          (fourierFibreInclusion_comp_fourierFirstProjection k a)) ≪≫
        boundedConstructibleUpperStarId (Profinite.padicAlgClRingObj ℓ) ℓ _) _ ≪≫
    Functor.leftUnitor _

/-- Proper base change along the rational point `a : Spec k → A'` for the compactly supported
direct image along `pr'` attached to the compactification `fourierProjectionCompactification k`:
weil-conjectures' compact-support base change morphism for the cartesian square
`isPullback_fourierFibreInclusion` is an isomorphism. -/
def fourierFibreBaseChangePastingIso (a : k) :
    boundedConstructibleLowerShriekOfCompactification ℓ (f := fourierSecondProjection k)
        (fourierProjectionCompactification k) ⋙
        boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierRationalPoint k a) ≅
      boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierFibreInclusion k a) ⋙
        boundedConstructibleLowerShriekOfCompactification ℓ (f := fourierLineStructure k)
          ((fourierProjectionCompactification k).ofIsPullback
            (isPullback_fourierFibreInclusion k a).overLeft) :=
  have := isIso_boundedConstructibleLowerShriekOfCompactificationBaseChangePasting_padicAlgCl ℓ
    (fourierProjectionCompactification k) (isPullback_fourierFibreInclusion k a)
  asIso (boundedConstructibleLowerShriekOfCompactificationBaseChangePasting ℓ
      (fourierProjectionCompactification k) (isPullback_fourierFibreInclusion k a))

/-- The compactly supported direct image along `A → Spec k` for the base-changed compactification
is `RΓ_c(A_k̄, -)` for the compactification `A ⊂ ℙ¹_k`, by independence of the compactification. -/
def fourierFibreCompactificationIso (a : k) :
    boundedConstructibleLowerShriekOfCompactification ℓ (f := fourierLineStructure k)
        ((fourierProjectionCompactification k).ofIsPullback
          (isPullback_fourierFibreInclusion k a).overLeft) ≅
      fourierLineCompactCohomology k ℓ :=
  boundedConstructibleLowerShriekOfCompactificationIso_padicAlgCl ℓ (f := fourierLineStructure k)
    ((fourierProjectionCompactification k).ofIsPullback
      (isPullback_fourierFibreInclusion k a).overLeft)
    (affineTraceLineCompactification (Spec (.of k)))

/-- `Rpr'_!(-)|_a ≅ RΓ_c(A_k̄, (-)|_{A × {a}})`, naturally on bounded constructible complexes on
`A × A'`. -/
def fourierFibreBaseChangeIso (a : k) :
    boundedConstructibleLowerShriekOfCompactification ℓ (f := fourierSecondProjection k)
        (fourierProjectionCompactification k) ⋙
        boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierRationalPoint k a) ≅
      boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierFibreInclusion k a) ⋙ fourierLineCompactCohomology k ℓ :=
  fourierFibreBaseChangePastingIso k ℓ a ≪≫
    Functor.isoWhiskerLeft _ (fourierFibreCompactificationIso k ℓ a)

/-- **The fibre formula** (Laumon (1.2.2.9), p. 144): the restriction of `FTψ(K)` to the rational
point `a` is `RΓ_c(A_k̄, K ⊗ L_a)[1]`, naturally in `K`. -/
def fourierFibreIso (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    boundedConstructibleArithmeticFourier k ℓ ψ ⋙
        boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierRationalPoint k a) ≅
      tensorRight (fourierFibreKernel k ℓ ψ a) ⋙ fourierLineCompactCohomology k ℓ ⋙
        shiftFunctor _ (1 : ℤ) :=
  Functor.isoWhiskerLeft
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierFirstProjection k) ⋙
        tensorRight (arithmeticFourierKernel k ℓ ψ) ⋙
        boundedConstructibleLowerShriekOfCompactification ℓ (f := fourierSecondProjection k)
          (fourierProjectionCompactification k))
      ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
        (fourierRationalPoint k a)).commShiftIso (1 : ℤ)) ≪≫
    Functor.isoWhiskerLeft
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierFirstProjection k) ⋙
        tensorRight (arithmeticFourierKernel k ℓ ψ))
      (Functor.isoWhiskerRight (fourierFibreBaseChangeIso k ℓ a) (shiftFunctor _ (1 : ℤ))) ≪≫
    Functor.isoWhiskerRight (fourierFibreProjectionIso k ℓ ψ a)
      (fourierLineCompactCohomology k ℓ ⋙ shiftFunctor _ (1 : ℤ))

/-- **The fibres of the arithmetic transform** (Laumon (1.2.2.1)–(1.2.2.2), pp. 141–142, and
(1.2.2.9), p. 144). -/
theorem arithmeticFourierFibre : ArithmeticFourierFibreStatement.{u} :=
  fun k _ _ ℓ _ _ ψ a ↦ ⟨⟨fourierFibreIso k ℓ ψ a⟩, nonempty_fourierFibreKernel_obj_iso k ℓ ψ a,
    nonempty_fourierFibreKernel_zero_iso k ℓ ψ⟩

end FibreFormula

end Langlands.Henniart.Laumon
