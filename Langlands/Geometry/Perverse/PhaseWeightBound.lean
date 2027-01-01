import Langlands.Geometry.Perverse.CharacterTests
import Langlands.Geometry.Perverse.FourierTwistRealization
import Langlands.Geometry.Perverse.FourierWeightFields

/-! # Applying the affine criterion to compact integrals with Fourier phases -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

local instance phaseFiniteType (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
local instance phaseCompact (X : Over (Spec (.of k))) [QuasiCompact X.hom] :
    QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
local instance phaseSeparated (X : Over (Spec (.of k))) [IsSeparated X.hom] :
    IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The heart criterion passes to any finite scheme over the base by finite direct image. -/
lemma DetectsHeart.finite (f : Y ⟶ X) [IsFinite f.left] (hd : DetectsHeart ι X) :
    DetectsHeart ι Y := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have r : PushStable ℓ f.left := boundedConstructible_rightDerivedLowerStar_obj ℓ f
  intro A
  let B : Heart ℓ X.left := ⟨(push ℓ f.left r).obj A.obj,
    affineUpper k (.inl inferInstance) ℓ Fact.out _ _ X.hom f.left r _ 0 A.property.1,
    ge_push_integral f.left r A.property.2⟩
  apply detectsUpperOfFinitePush f.left
  exact DetectsUpper.of_iso ((realizationPushIso f r).app A.obj ≪≫
    (WeilComplex.derivedLowerShriekObjIsoDerivedLowerStar f.left
      ((weilRealization k ℓ Y).obj A.obj)).symm) (hd B)

local notation "D" => WeilComplex.derivedLowerShriek k ℓ

variable (ψ : AddChar k (PadicAlgCl ℓ))

/-- Nonpositivity of the compact projections after finite étale base change
and twisting by a pullback of the kernel of the product pairing. -/
def PhaseUpper (p : Y ⟶ X) (A : Db ℓ Y.left) : Prop :=
  ∀ (T V : Over (Spec (.of k))) [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    [IsSeparated T.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]
    (b : T ⟶ X) (a : V ⟶ Y) (r : V ⟶ T) [IsFinite b.left] [Etale b.left],
    IsPullback a.left r.left p.left b.left →
    ∀ (z : V.left ⟶ affinePlane k) [z.IsOver (Spec (.of k))],
      le ℓ T.left 0 ((boundedConstructibleLowerShriek ℓ r).obj
        ((pull ℓ a.left).obj A ⊗ phase (X := V) ψ z))

private def phaseBoundAt (p : Y ⟶ X) [IsAffineHom p.left] [LocallyOfFiniteType p.left]
    (A : Db ℓ Y.left) (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ)
    {U : Scheme.{u}} [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    [QuasiCompact (U ↘ Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))]
    (a : U ⟶ Y.left) [a.IsOver (Spec (.of k))] [IsFinite a]
    (z : U ⟶ affinePlane k) [z.IsOver (Spec (.of k))] : Prop :=
  (((D) (a ≫ p.left)).obj
    ((WeilComplex.tensorLisse ((WeilSheaf.upperStar z).obj (fourierKernel ψ))
      ((isLisse_fourierKernel ψ).upperStar z)).obj
      ((WeilComplex.upperStar a).obj ((weilRealization k ℓ Y).obj A)))).IsMixedOfWeightsAtMost ι w

section
variable {T V : Over (Spec (.of k))} [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    [IsSeparated T.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]

set_option maxHeartbeats 1200000 in
private def phaseIso (a : V ⟶ Y) [IsFinite a.left] (A : Db ℓ Y.left)
    (z : V.left ⟶ affinePlane k) [z.IsOver (Spec (.of k))] :
    (weilRealization k ℓ V).obj ((pull ℓ a.left).obj A ⊗ phase (X := V) ψ z) ≅
      (WeilComplex.tensorLisse ((WeilSheaf.upperStar z).obj (fourierKernel ψ))
        ((isLisse_fourierKernel ψ).upperStar z)).obj
        ((WeilComplex.upperStar a.left).obj ((weilRealization k ℓ Y).obj A)) :=
  (phaseRealization (X := V) ψ z).app ((pull ℓ a.left).obj A) ≪≫
    (WeilComplex.tensorLisse ((WeilSheaf.upperStar z).obj (fourierKernel ψ))
      ((isLisse_fourierKernel ψ).upperStar z)).mapIso ((weilRealizationUpperStarIso ℓ a).app A)

set_option maxHeartbeats 1400000 in
private lemma phaseTest (p : Y ⟶ X) [IsAffineHom p.left] [LocallyOfFiniteType p.left]
    {A : Db ℓ Y.left} (hd : DetectsHeart ι X) (h : Tested ι w Y A) (hu : PhaseUpper ψ p A)
    (b : T ⟶ X) (a : V ⟶ Y) (r : V ⟶ T) [IsFinite b.left] [Etale b.left]
    [IsFinite a.left] [Etale a.left] (c : IsPullback a.left r.left p.left b.left)
    (z : V.left ⟶ affinePlane k) [hz : z.IsOver (Spec (.of k))] :
    phaseBoundAt ψ p A ι w a.left z := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have : IsAffineHom r.left := MorphismProperty.of_isPullback c inferInstance
  have : LocallyOfFiniteType r.left := MorphismProperty.of_isPullback c inferInstance
  have ht : TrivialOnCover (phase (X := V) ψ z) := (fourierKernelTrivialOnCover k ℓ ψ).pull z
  have H := Tested.shriek r ((h.pullback a).tensor ht) (hu T V b a r c z) (hd.finite b)
  have H' := H.of_iso (((D) r.left).mapIso (phaseIso ψ a A z))
  obtain ⟨e⟩ := WeilComplex.nonempty_iso_derivedLowerShriek_comp (k₀ := k) (l := ℓ) r.left b.left
  obtain ⟨d⟩ := WeilComplex.nonempty_iso_derivedLowerShriek_of_eq (k₀ := k) (l := ℓ) c.w
  exact (H'.derivedLowerShriek b.left).of_iso ((d ≪≫ e).symm.app _)

end

set_option maxHeartbeats 1400000 in
lemma phaseFieldTests (p : Y ⟶ X) [IsAffineHom p.left] [LocallyOfFiniteType p.left]
    (q : Y.left ⟶ affineLine k) [q.IsOver (Spec (.of k))]
    {A : Db ℓ Y.left} (hd : DetectsHeart ι X) (h : Tested ι w Y A) (hu : PhaseUpper ψ p A) :
    FieldFourierTests ι w p.left q ψ ((weilRealization k ℓ Y).obj A) := by
  intro L _ _ _ _ t _ V _ _ _ _ a c _ _ _ _ z hz hv _ _
  change phaseBoundAt ψ p A ι w a z
  let g := specOver L ↘ Spec (.of k)
  have : Etale g := by
    unfold g
    rw [specOver_over]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr
      (Algebra.Etale.of_isReduced_of_perfectField k L))
  let b := pullback.fst X.hom g
  let d := pullback.snd X.hom g
  have hX : IsPullback b d X.hom g := IsPullback.of_hasPullback _ _
  have : IsFinite b := MorphismProperty.of_isPullback hX.flip inferInstance
  have : Etale b := MorphismProperty.of_isPullback hX.flip inferInstance
  let T := Over.mk (b ≫ X.hom)
  let W := Over.mk (V ↘ Spec (.of k))
  let B : T ⟶ X := Over.homMk b rfl
  let F : W ⟶ Y := Over.homMk a (comp_over a _)
  have : IsFinite B.left := ‹IsFinite b›
  have : Etale B.left := ‹Etale b›
  have : IsFinite F.left := ‹IsFinite a›
  have : Etale F.left := ‹Etale a›
  have : LocallyOfFiniteType T.hom := inferInstanceAs (LocallyOfFiniteType (b ≫ X.hom))
  have : QuasiCompact T.hom := inferInstanceAs (QuasiCompact (b ≫ X.hom))
  have : IsSeparated T.hom := inferInstanceAs (IsSeparated (b ≫ X.hom))
  have : LocallyOfFiniteType W.hom := ‹LocallyOfFiniteType (V ↘ Spec (.of k))›
  have : QuasiCompact W.hom := ‹QuasiCompact (V ↘ Spec (.of k))›
  have : IsSeparated W.hom := ‹IsSeparated (V ↘ Spec (.of k))›
  have hc : IsPullback a c (p.left ≫ X.hom) g := by rw [Over.w]; exact hv
  obtain ⟨r, hrb, hrd⟩ := hX.exists_lift (a ≫ p.left) c (by rw [Category.assoc, hc.w])
  let R : W ⟶ T := Over.homMk r (by
    change r ≫ b ≫ X.hom = V ↘ Spec (.of k)
    rw [← Category.assoc, hrb, Category.assoc, Over.w]
    exact comp_over a _)
  have hs : IsPullback a r p.left b := by
    rw [← hrd] at hc
    exact hc.of_bot hrb.symm hX
  exact phaseTest ψ p hd h hu B F R hs z (hz := hz)

set_option maxHeartbeats 1200000 in
/-- Compact integrals against all phases detect the bound if they are perverse. -/
lemma Tested.upperOfPhase (p : Y ⟶ X) (q : Y.left ⟶ affineLine k)
    (c : IsPullback p.left q X.hom (affineLine k ↘ Spec (.of k))) (hψ : ψ ≠ 1)
    {A : Db ℓ Y.left} (h : Tested ι w Y A) (hd : DetectsHeart ι X)
    (hu : PhaseUpper ψ p A) : ArithmeticWeightLE ι w Y A := by
  have : q.IsOver (Spec (.of k)) := ⟨c.w.symm.trans (Over.w p)⟩
  have : IsAffineHom p.left := MorphismProperty.of_isPullback c.flip inferInstance
  have : LocallyOfFiniteType p.left := MorphismProperty.of_isPullback c.flip inferInstance
  have : LocallyOfFiniteType q := MorphismProperty.of_isPullback c inferInstance
  have : QuasiCompact q := MorphismProperty.of_isPullback c inferInstance
  have : IsSeparated q := MorphismProperty.of_isPullback c inferInstance
  exact recoverFourier p.left q ψ c hψ h.2.1
    (fourierTestsOfFields p.left q ψ (phaseFieldTests ψ p q hd h hu))

end Langlands.Geometry.Perverse.WeightAmplification
