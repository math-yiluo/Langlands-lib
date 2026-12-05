import Langlands.Correspondence.Laumon.ProperCurveConstantFamily
import Langlands.Correspondence.Laumon.ChartSpecializationTwist
import Langlands.Correspondence.Laumon.ChartSpecializationRestriction
import Langlands.Correspondence.Laumon.FourierRealization
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Curve

/-!
# Vanishing cycles of constant families on proper smooth curves

Let `Y` be a proper smooth integral curve over a field `k` of characteristic `p` and
`X = Y ×_k S` its base change to `S = Spec A` along a morphism `S ⟶ Spec k`, with projections
`g : X ⟶ Y` and `f : X ⟶ S`. Let `κ` be a finite field with `char κ ≠ ℓ` and
`ι : A →+* endStrictRing κ` a map to its strict trait. For every bounded constructible
`ℚ̄_ℓ`-complex `K` on `Y`, with `ℓ ≠ p`, and every `n : ℤ`, the vanishing cycles of `(Lg^* K)[n]`
on the strict chart given by `ι` are zero. This is an `ℓ`-adic analogue of the universal local
acyclicity of SGA 4½, *Th. finitude*, Corollaire 2.16 (printed p. 243). The exposé assumes
throughout a noetherian base scheme and a left noetherian coefficient ring annihilated by an
integer invertible on the base (opening paragraph, printed p. 233), and Corollaire 2.16 takes the
base to be the spectrum of a field. The `ℓ`-adic version is not deduced from it: it is obtained
from `isIso_chartSpecialization_of_properCurve_constantFamily` of
`Langlands.Correspondence.Laumon.ProperCurveConstantFamily`, which proves the invertibility of
specialization by the argument of Lemme 2.15 (printed p. 243).

The module also records that the vanishing cycles of a complex are zero exactly when its
specialization map is an isomorphism, and that this property depends only on the isomorphism
class of the complex. The case of the projective line `ℙ¹_k` over a finite field `k` and the end
trait of a finite extension `κ/k` is
`isZero_vanishingCycles_projectiveLine_constantFamily`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Criterion

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {κ : Type u} [Field κ] {A : Type u} [CommRing A] {ι : A →+* endStrictRing κ}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The vanishing cycles of a complex `B` on `X` are zero exactly when the specialization map
of `B` is an isomorphism: they are the third vertex of a distinguished triangle on it. -/
theorem isZero_vanishingCycles_iff
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    IsZero (vanishingCycles Λ (ι := ι) f B) ↔ IsIso (nearbySpecialization Λ (ι := ι) f B) :=
  Triangle.isZero₃_iff_isIso₁ _
    (chosenCoconeTriangle_distinguished (chartSpecialization Λ f (strictChartPullback Λ ι f B)))

/-- Whether the vanishing cycles of a complex are zero depends only on its isomorphism class. -/
theorem isZero_vanishingCycles_iff_of_iso
    {B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} (e : B ≅ B') :
    IsZero (vanishingCycles Λ (ι := ι) f B) ↔ IsZero (vanishingCycles Λ (ι := ι) f B') := by
  rw [isZero_vanishingCycles_iff, isZero_vanishingCycles_iff]
  exact isIso_chartSpecialization_iff_of_iso Λ f (L((strictChartProjection ι f)^*⟦Λ⟧).mapIso e)

end Criterion

section ProperCurve

variable {k κ : Type u} [Field k] [Field κ] [Finite κ]
  {A : Type u} [CommRing A] (ι : A →+* endStrictRing κ) {X : Scheme.{u}}
  {Y : Over (Spec (.of k))} {f : X ⟶ Spec (.of A)} {g : X ⟶ Y.left}
  {b : Spec (.of A) ⟶ Spec (.of k)}
  (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

/-- **Vanishing cycles of a constant family on a proper smooth curve**, an `ℓ`-adic analogue of
SGA 4½, *Th. finitude*, Corollaire 2.16: for a proper smooth integral curve `Y` over `k` of
dimension at most one, its base change `X = Y ×_k Spec A` with projections `g` and `f`, a finite
field `κ` with `char κ ≠ ℓ` and `ι : A →+* endStrictRing κ`, a bounded constructible
`ℚ̄_ℓ`-complex `K` on `Y` and `n : ℤ`, the vanishing cycles of `(Lg^* K)[n]` on the strict chart
given by `ι` are zero. The specialization map is invertible by
`isIso_chartSpecialization_of_properCurve_constantFamily`. -/
theorem isZero_vanishingCycles_of_properCurve_constantFamily (hℓ : ringChar κ ≠ ℓ)
    [IsProper Y.hom] [Smooth Y.hom] [IsIntegral Y.left] (hd : topologicalKrullDim Y.left ≤ 1)
    (h : IsPullback g f Y.hom b) (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    IsZero (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := ι) f
      ((shiftFunctor _ n).obj (L((g)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K.obj))) := by
  let Λ := Profinite.padicAlgClRingObj ℓ
  let p := strictChartProjection ι f
  have hs := isIso_chartSpecialization_shift Λ f
    (isIso_chartSpecialization_of_properCurve_constantFamily ι ℓ hℓ hd h K) n
  let e : strictChartPullback Λ ι f ((shiftFunctor _ n).obj (L((g)^*⟦Λ⟧).obj K.obj)) ≅
      (shiftFunctor _ n).obj (L((p ≫ g)^*⟦Λ⟧).obj K.obj) :=
    (L((p)^*⟦Λ⟧).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso ((leftDerivedUpperStarComp Λ p g).symm.app K.obj)
  exact (isZero_vanishingCycles_iff Λ f _).2 ((isIso_chartSpecialization_iff_of_iso Λ f e).2 hs)

end ProperCurve

section ProjectiveLine

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [hℓ : Fact (ringChar k ≠ ℓ)]
  {κ : Type u} [Field κ] [Algebra k κ] [Finite κ] {X : Scheme.{u}}
  {g : X ⟶ ProjectiveLine (Spec (.of k))} {f : X ⟶ Spec (.of (endRing κ))}

/-- **Vanishing cycles of a constant family on the projective line**: let `k` be a finite field,
`ℓ ≠ char k` a prime, `κ/k` a finite extension and `X = ℙ¹_k ×_k S` the base change of the
projective line to the end trait `S = Spec (endRing κ)` along `k → κ → endRing κ`, with
projections `g` and `f`. For every bounded constructible `ℚ̄_ℓ`-complex `K` on `ℙ¹_k` and every
`n : ℤ`, the vanishing cycles of `(Lg^* K)[n]` over the strict trait are zero. -/
theorem isZero_vanishingCycles_projectiveLine_constantFamily
    (h : IsPullback g f (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom ((endConstantHom κ).comp (algebraMap k κ)))))
    (K : Dᵇc(ProjectiveLine (Spec (.of k)))⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    IsZero (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom κ) f
      ((shiftFunctor _ n).obj (L((g)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K.obj))) := by
  let Y := fourierDualCompletion k
  have : CharP κ (ringChar k) :=
    charP_of_injective_ringHom (algebraMap k κ).injective (ringChar k)
  have hℓκ : ringChar κ ≠ ℓ := ringChar.eq κ (ringChar k) ▸ hℓ.out
  have : IsProper Y.hom := by
    change IsProper ((ProjectiveLine (Spec (.of k)) ↘ Spec (.of k)) ≫ 𝟙 _)
    infer_instance
  have : Smooth Y.hom := by
    change Smooth ((ProjectiveLine (Spec (.of k)) ↘ Spec (.of k)) ≫ 𝟙 _)
    have := ProjectiveLine.smoothOfRelativeDimension_one (Spec (.of k))
    have := SmoothOfRelativeDimension.smooth 1 (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k))
    infer_instance
  have : IsIntegral Y.left := inferInstanceAs (IsIntegral (ProjectiveLine (Spec (.of k))))
  have hY : IsPullback (g : X ⟶ Y.left) f Y.hom
      (Spec.map (CommRingCat.ofHom ((endConstantHom κ).comp (algebraMap k κ)))) := by
    change IsPullback g f ((ProjectiveLine (Spec (.of k)) ↘ Spec (.of k)) ≫ 𝟙 _) _
    rw [Category.comp_id]
    exact h
  exact isZero_vanishingCycles_of_properCurve_constantFamily (endStrictRingHom κ) ℓ hℓκ
    (Y := Y) (topologicalKrullDim_projectiveLine_le_one k) hY K n

end ProjectiveLine

end Langlands.Henniart.Laumon
