import Langlands.Geometry.Perverse.PhaseWeightBound
import Langlands.Geometry.Perverse.LineStepReduction
import Langlands.Geometry.Perverse.OpenRestrictionProof
import Langlands.Correspondence.Laumon.LocalFourierCompletedTwist

/-! # A geometric condition on punctured lines implying the upper weight criterion -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

attribute [local instance] phaseFiniteType phaseCompact phaseSeparated

variable {X Y U : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]

set_option maxHeartbeats 1000000 in
/-- Extension by zero along an affine open immersion preserves the tests. -/
lemma Tested.extend (j : U ⟶ Y) [IsOpenImmersion j.left] [IsAffineHom j.left]
    {A : Db ℓ U.left} (h : Tested ι w U A) :
    Tested ι w Y ((boundedConstructibleLowerShriek ℓ j).obj A) := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let e := (weilRealizationLowerShriekIso ℓ j (compactificationOverField j)).app A
  refine ⟨⟨?_, ge_affineShriek j h.1.2⟩, ?_, ?_⟩
  · exact (le ℓ Y.left 0).prop_of_iso
      ((boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek ℓ j).app A).symm
      (le_extendByZero ℓ j.left (openExtensionStable ℓ j.left) Y.hom A _ h.1.1)
  · obtain ⟨v, hv⟩ := h.2.1
    exact ⟨v, (hv.derivedLowerShriek j.left).of_iso e.symm⟩
  · intro W _ _ _ _ _ i _ _
    let F := WeilComplex.upperStar (k₀ := k) (l := ℓ) i ⋙
      WeilComplex.derivedLowerShriek k ℓ (W ↘ Spec (.of k)) ⋙ WeilComplex.homologySheaf 0
    exact (onTestsAffineShriek j.left h.2.2 W i).of_iso (F.mapIso e.symm)

lemma RealizedUpper.of_extend (j : U ⟶ Y) [IsOpenImmersion j.left] [IsAffineHom j.left]
    {A : Db ℓ U.left} (h : ArithmeticWeightLE ι w Y ((boundedConstructibleLowerShriek ℓ j).obj A)) :
    ArithmeticWeightLE ι w U A := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let e := (boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek ℓ j).app A
  let u := asIso ((extendPull ℓ j.left (openExtensionStable ℓ j.left)).unit.app A)
  exact RealizedUpper.of_iso ((pull ℓ j.left).mapIso e ≪≫ u.symm) (RealizedUpper.pullback j h)

set_option maxHeartbeats 1000000 in
/-- The bound on a punctured open follows by extending a twist by zero and
applying the criterion with phases to that extension. -/
lemma Tested.onOpen (p : Y ⟶ X) (q : Y.left ⟶ affineLine k)
    (c : IsPullback p.left q X.hom (affineLine k ↘ Spec (.of k)))
    (j : U ⟶ Y) [IsOpenImmersion j.left] [IsAffineHom j.left]
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    {A : Db ℓ Y.left} (h : Tested ι w Y A) (hd : DetectsHeart ι X)
    (K : Db ℓ U.left) (ht : TrivialOnCover K)
    (hu : PhaseUpper ψ p ((boundedConstructibleLowerShriek ℓ j).obj ((pull ℓ j.left).obj A ⊗ K))) :
    ArithmeticWeightLE ι w U ((pull ℓ j.left).obj A) := by
  have hj := h.pullback j
  have he := Tested.extend j (hj.tensor ht)
  exact RealizedUpper.of_tensor hj.2.1 ht
    (RealizedUpper.of_extend j (he.upperOfPhase ψ p q c hψ hd hu))

/-- A relative line has enough punctured opens if each finite point lifts to
one such open after a finite étale base change, with a twist making compact
pushforward nonpositive for every phase. -/
def EnoughPunctures (ψ : AddChar k (PadicAlgCl ℓ)) : Prop :=
  ∀ (X Y : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (p : Y ⟶ X) (q : Y.left ⟶ affineLine k),
    IsPullback p.left q X.hom (affineLine k ↘ Spec (.of k)) →
    ∀ (A : Heart ℓ Y.left) (y : Y.left.finitePoints),
      ∃ (T V U : Over (Spec (.of k))) (_ : LocallyOfFiniteType T.hom) (_ : QuasiCompact T.hom)
        (_ : IsSeparated T.hom) (_ : LocallyOfFiniteType V.hom) (_ : QuasiCompact V.hom)
        (_ : IsSeparated V.hom) (_ : LocallyOfFiniteType U.hom) (_ : QuasiCompact U.hom)
        (_ : IsSeparated U.hom) (b : T ⟶ X) (a : V ⟶ Y) (r : V ⟶ T) (j : U ⟶ V)
        (K : Db ℓ U.left), IsFinite b.left ∧ Etale b.left ∧
        IsPullback a.left r.left p.left b.left ∧ IsOpenImmersion j.left ∧ IsAffineHom j.left ∧
        y.1 ∈ Set.range (j.left ≫ a.left) ∧ TrivialOnCover K ∧
        PhaseUpper ψ r ((boundedConstructibleLowerShriek ℓ j).obj
          ((pull ℓ j.left).obj ((pull ℓ a.left).obj A.obj) ⊗ K))

set_option maxHeartbeats 1400000 in
lemma lineStepOfPunctures (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (hp : EnoughPunctures ψ) : LineStep ι k := by
  intro X _ _ _ hd _ Y _ _ _ f q hf c A hm w hw
  let p : Y ⟶ X := Over.homMk f hf
  have h : Tested ι w Y A.obj := ⟨A.property, hm, hw⟩
  apply boundOfPieces hm
  intro y
  obtain ⟨T, V, U, _, _, _, _, _, _, _, _, _, b, a, r, j, K, _, _, d, _, _, hy, ht, hu⟩ :=
    hp X Y p q c A y
  have : IsFinite a.left := MorphismProperty.of_isPullback d.flip inferInstance
  have : Etale a.left := MorphismProperty.of_isPullback d.flip inferInstance
  have cr : IsPullback r.left (a.left ≫ q) T.hom (affineLine k ↘ Spec (.of k)) := by
    rw [← Over.w b]
    exact d.flip.paste_vert c
  have hU := (h.pullback a).onOpen r (a.left ≫ q) cr j ψ hψ (hd.finite b) K ht hu
  refine ⟨U.left, inferInstance, inferInstance, inferInstance, j.left ≫ a.left, inferInstance, hy, ?_⟩
  let e := (weilRealizationUpperStarIso ℓ j).app ((pull ℓ a.left).obj A.obj) ≪≫
    (WeilComplex.upperStar j.left).mapIso ((weilRealizationUpperStarIso ℓ a).app A.obj) ≪≫
    (WeilComplex.upperStarCompIso j.left a.left).symm.app ((weilRealization k ℓ Y).obj A.obj)
  exact WeilComplex.IsMixedOfWeightsAtMost.of_iso e hU

theorem weightSubquotients_of_punctures
    (h : ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
      (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → EnoughPunctures ψ) :
    WeightSubquotientsStatement.{u} := by
  apply weightSubquotients_of_lineStep
  intro k _ _ ℓ _ _ ι
  obtain ⟨ψ, hψ⟩ := exists_addChar_padicAlgCl_ne_one k ℓ
  exact lineStepOfPunctures ψ hψ (h k ℓ ψ hψ)

end Langlands.Geometry.Perverse.WeightAmplification
