import Langlands.Ngo.Hitchin.KostantPicardFormulas
import Langlands.Ngo.Hitchin.NeutralTorusChartProof
import Langlands.Ngo.Hitchin.RegularTorusGeometry
import Langlands.Ngo.Hitchin.TwistedWeylTorsorProof
import Langlands.Ngo.Hitchin.LineTorusEvaluationProof
import Langlands.AlgebraicGeometry.ClosedFibreOpenIntegrality
import Langlands.Ngo.Hitchin.TorusChartBaseChangeProof
import Langlands.Ngo.ToralTwistTorsorProof
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Ngo.CentralFrameEvaluationProof
import Langlands.Ngo.Hitchin.DiscBranchProof
import Langlands.Ngo.Hitchin.DiscCentreChartProof
import Langlands.Ngo.Hitchin.DiscParameterProof
import Langlands.Ngo.Hitchin.DiscSheetProof
import Langlands.Ngo.Hitchin.LineArcCentreProof
import Langlands.Ngo.Hitchin.MarkedPicardSheetsProof
import Langlands.Ngo.Hitchin.MarkedTameSheetsProof
import Langlands.Ngo.Hitchin.NeutralDivisionProof
import Langlands.Ngo.Hitchin.RotatingBranchProof
import Langlands.Ngo.Hitchin.SheetRotationProof
import Langlands.Ngo.Hitchin.SplitPicardEvaluationProof
import Langlands.Ngo.Hitchin.TameBranchExtensionProof
import Langlands.Ngo.Hitchin.TameSheetCentreProof
import Langlands.Ngo.Local.GeometricArcCentreProof
import Langlands.Ngo.Local.TwistedArcCentreProof

/-! # The marked formulas in the twisted Kostant family -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6600000
open Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.Lie
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

universe u v w e

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup
open Langlands.Endoscopy.Nonstandard Local

namespace KostantPicardFormulas

private def evaluationDatum {I : Type w} [Finite I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    (R : RootDatum I M N) [R.IsReduced] (Δ : R.Base) : BasedDatum.{w,u,u} where
  I := I
  X := M
  Y := N
  datum := R
  base := Δ

private lemma regularFibreDense {k Ω : Type u} [Field k] [Field Ω] (X : Over (Spec (.of k)))
    [Smooth X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {C : Over X.left} (rs : C.left.Opens) {t : Spec (.of Ω) ⟶ Spec (.of k)}
    (a : Parameter X C (Over.mk t))
    (h : (regularOpen X rs a : Set (family X (Over.mk t)).left).Nonempty) :
    QuasiCompact (regularOpen X rs a).ι ∧ IsSchemeTheoreticallyDominant (regularOpen X rs a).ι := by
  let p : (family X (Over.mk t)).left ⟶ Spec (.of Ω) := projection X (Over.mk t)
  have : GeometricallyIntegral X.hom :=
    Langlands.AlgebraicGeometry.geometricallyIntegral_of_smooth_geometricallyConnected _
  have : IsIntegral (family X (Over.mk t)).left := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : AlgebraicGeometry.IsNoetherian (family X (Over.mk t)).left :=
    stacks_isNoetherian_of_locallyOfFiniteType p
  have : IsDominant (regularOpen X rs a).ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    exact (regularOpen X rs a).isOpen.dense h
  exact ⟨inferInstance, .of_isDominant _⟩

private theorem from_evaluation :
  ∀ (R : BasedDatum.{w,u,u}) {Θ : Type v} [Group Θ] [Finite Θ] [Finite R.datum.weylGroup]
    (δ : Θ →* R.datum.Aut) {B : Scheme.{u}} {X : Over B}
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {T C P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}
    [IsFinite π.left] [IsFinite P.hom] [Etale (π.left ∣_ rs)] [Etale P.hom]
    [Surjective (π.left ∣_ rs)] [Surjective P.hom]
    {J : CommGroupScheme C.left} [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (H : RegularTorusChart rs π P J R.X)
    {W : GroupScheme X.left} {F : DeckSections P W (weylAction δ)}
    {α : W.SchemeAction T} {hπ : α.IsInvariant π},
    SimplyTransitiveOver X rs π α → F.IsSplitting → H.RespectsDeck δ F α hπ →
    H.HasDiscCentre R →
    (∀ (k : Type u) [Field k] (_ : Spec (.of k) ⟶ B), IsUnit (Nat.card R.datum.weylGroup : k)) →
    (∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ B)
      (a : Parameter X C (Over.mk s)), (regularOpen X rs a : Set (family X (Over.mk s)).left).Nonempty →
      ∃ ev : TorusEvaluation X π P J R.X a, ev.RespectsDeck δ F α hπ ∧ ev.Extends H) →
    ∀ (J' : CommGroupScheme C.left) [Smooth J'.X.hom]
      (i : J' ⟶ J), IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i) →
      (∃! H', CompatibleTorusCharts i H' H) ∧
      ∀ H', CompatibleTorusCharts i H' H → ∀ (K : Type e) [Field K] [IsAlgClosed K],
        SplitPicardFormulas X R.datum H F α hπ H' (cameralRepresentation δ)
          (cameralReflectionSubgroup δ (K := K)) := by
  intro R Θ _ _ _ δ B X _ _ _ T C P rs π _ _ _ _ _ _ J _ _ H W F α hπ hst hZ hresp hdc hW heval J' _ i hi
  have : GeometricallyConnected (J.X.hom ∣_ rs) := H.geometricallyConnected
  refine ⟨(neutralTorusChart _ X _ rs J J' i hi).2 _ π P R.X H, ?_⟩
  intro H' hcompat L _ _
  exact splitPicardEvaluation discBranch rotatingBranch discParameter discSheet tameBranchExtension
    tameSheetCentreProof neutralDivision sheetRotation markedTameSheets markedPicardSheets
    R δ i hi H H' hst hZ hresp hcompat hdc hW heval L

/-- The assertions for all base changes of the chart to smooth proper curves. -/
private def OnCurves {k₀ : Type u} [Field k₀] {X₀ : Over (Spec (.of k₀))} (D : LineBundle X₀.left)
    {I : Type w} [Finite I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    {R : RootDatum I M N} {Θ : Type v} [Group Θ] {τ : EtaleRightTorsor X₀.left Θ} {α : Θ →* R.Aut}
    {U : ToralTwist X₀.hom τ α} {d : ToralDilation k₀ R} (E : U.Dilation d)
    (W : U.Weyl) (P₀ : Over X₀.left) (s : τ.F.obj (op P₀))
    (hs : ∀ Z : Over X₀.left, Function.Bijective fun t : Z ⟶ P₀ => τ.F.map t.op s)
    (J₀ : CommGroupScheme (E.twistedBase D).left) [Smooth J₀.X.hom]
    (H₀ : RegularTorusChart (E.twistedRegular D) (E.twistedCover D) P₀ J₀ M) : Prop :=
  ∀ (k : Type u) [Field k] (b : Spec (.of k) ⟶ Spec (.of k₀)) (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (q : X.left ⟶ X₀.left), q ≫ X₀.hom = X.hom ≫ b →
    let p := pullback.fst (E.twistedBase D).hom q
    let J := (CommGroupScheme.baseChange p).obj J₀
    letI : Smooth J.X.hom := inferInstanceAs (Smooth (pullback.snd J₀.X.hom p))
    let H := H₀.pullback q
    let π := (Over.pullback q).map (E.twistedCover D)
    let σ := Lie.pullAction q (W.twistedAction E D)
    let Z := (W.deckSections s hs).pullback q
    ∃ hπ : σ.IsInvariant π, H.RespectsDeck α Z σ hπ ∧
      ∀ (J' : CommGroupScheme (pullback (E.twistedBase D).hom q)) [Smooth J'.X.hom]
        (i : J' ⟶ J), IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i) →
        (∃! H', CompatibleTorusCharts i H' H) ∧
        ∀ H', CompatibleTorusCharts i H' H → ∀ (L : Type e) [Field L] [IsAlgClosed L],
          SplitPicardFormulas X R H Z σ hπ H' (cameralRepresentation α)
            (cameralReflectionSubgroup α (K := L))

/-- The line chart on any smooth affine twist with central representatives
on discs gives the assertions on curves. -/
private def PullbackFormulas : Prop :=
  ∀ (k₀ : Type u) [Field k₀] (X₀ : Over (Spec (.of k₀))) (D : LineBundle X₀.left)
    {I : Type w} [Finite I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    (R : RootDatum I M N) [R.IsReduced] (Δ : R.Base) (_hgk : GoodCharacteristic k₀ Δ)
    {Θ : Type v} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X₀.left Θ} {α : Θ →* R.Aut}
    {U : ToralTwist X₀.hom τ α} {d : ToralDilation k₀ R} (E : U.Dilation d)
    {Jc : CommGroupScheme U.base.bundle.left} (ev : Cameral.Evaluation U Jc.toGrp) (he : ev.Regular)
    {σc : Dilation ((Over.map U.base.bundle.hom).obj Jc.X)}
    (hc : GroupDilation Jc.toGrp (.ofGm E.baseAction) σc)
    (W : U.Weyl) (P₀ : Over X₀.left) [IsFinite P₀.hom] [Etale P₀.hom] [Surjective P₀.hom]
    (s : τ.F.obj (op P₀)) (hs : ∀ Z : Over X₀.left, Function.Bijective fun t : Z ⟶ P₀ => τ.F.map t.op s),
    let J₀ := hc.commGroup (scalarTwist σc D) (scalarTwist (.ofGm E.baseAction) D)
    let H₀ := cameralLineChart (X := X₀) (J := Jc) s ev he E hc cameralDilation twistedTorusChart hs W D
    ∀ [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom],
      H₀.HasDiscCentre (evaluationDatum R Δ) →
      OnCurves.{u,v,w,e} D E W P₀ s hs J₀ H₀

private theorem pullback_formulas :
    PullbackFormulas.{u,v,w,e} := by
  intro k₀ _ X₀ D I _ M N _ _ _ _ _ _ R _ Δ hgk Θ _ _ τ α U d E Jc ev he σc hc W P₀ _ _ _ s hs
    J₀ H₀ _ haf hc₀ k _ b X _ _ _ q h p J H π σ Z
  let R' := evaluationDatum R Δ
  have : Smooth J.X.hom := inferInstanceAs (Smooth (pullback.snd J₀.X.hom p))
  let rs₀ := E.twistedRegular D
  let π₀ := E.twistedCover D
  let Z₀ := W.deckSections s hs
  let σ₀ := W.twistedAction E D
  let rs := p ⁻¹ᵁ rs₀
  let P := (Over.pullback q).obj P₀
  have cover := toralTwistCover k₀ R _ hgk X₀.hom τ α U
  have := cover.1
  have := cover.2.1
  have := cover.2.2.1
  have := cover.2.2.2
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hst₀ : SimplyTransitiveOver X₀ rs₀ π₀ σ₀ :=
    twistedWeylTorsor X₀ E D W (toralTwistTorsor k₀ R _ hgk X₀.hom τ α U W)
  have base :=
    torusChartBaseChange.{u,v,w,u} X₀ X q rs₀ π₀ σ₀ (W.twistedAction_invariant E D) hst₀
  have : IsFinite π.left := base.1
  have : Flat π.left := base.2.1
  have : Surjective π.left := base.2.2.1
  have : Etale (π.left ∣_ rs) := base.2.2.2.1
  have hst := base.2.2.2.2.1
  have hπ : σ.IsInvariant π := base.2.2.2.2.2.choose
  have hresp : H.RespectsDeck α Z σ hπ := base.2.2.2.2.2.choose_spec α Z₀ H₀
    (cameralLineChart_spec (J := Jc) s ev he E hc cameralDilation twistedTorusChart hs W D).2
  refine ⟨hπ, hresp, ?_⟩
  have : Surjective (π.left ∣_ rs) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict _ _).flip inferInstance
  have : IsFinite P.hom := inferInstanceAs (IsFinite (pullback.snd P₀.hom q))
  have : Etale P.hom := inferInstanceAs (Etale (pullback.snd P₀.hom q))
  have : Surjective P.hom := inferInstanceAs (Surjective (pullback.snd P₀.hom q))
  have : IsAffineHom J.X.hom := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback J₀.X.hom p) haf
  have hZ : Z.IsSplitting := (W.deckSections_isSplitting s hs).pullback q
  -- Invertibility passes along both field maps.
  have hW (Ω : Type u) [Field Ω] (b₁ : Spec (.of Ω) ⟶ Spec (.of k)) :
      IsUnit (Nat.card R.weylGroup : Ω) := by
    have hunit := (weylOrderUnit k₀ I M N R Δ hgk).2.map (Spec.preimage (b₁ ≫ b)).hom
    rwa [map_natCast] at hunit
  have hdc : H.HasDiscCentre R' :=
    discCentreChart.{u,v,w}.2 (X := X₀) (X' := X) (J := J₀) R' H₀ q b h hc₀
  refine from_evaluation.{u,v,w,e} R' α H hst hZ hresp hdc hW ?_
  have hflat : Flat J.X.hom := inferInstanceAs (Flat (pullback.snd J₀.X.hom p))
  intro Ω _ _ s₁ p₁ hne
  have hdense := regularFibreDense X rs p₁ hne
  have ht : (cameralTorusChart (J := Jc) s ev he).IsLineTwist E D hc H₀ :=
    (cameralLineChart_spec (J := Jc) s ev he E hc cameralDilation twistedTorusChart hs W D).1
  exact
    (@lineTorusEvaluation _ _ X₀ X q k₀ _ M _ I _ N _ R Θ _ τ α X₀.hom U P₀ s Jc ev he d E D σc hc
      H₀ ht _ _ hflat _ p₁ hdense.1 hdense.2 _ Z σ hπ hresp).exists

end KostantPicardFormulas

open KostantPicardFormulas in
/-- The line-twisted Kostant centralizer admits a normalized root evaluation.
Every normalized regular evaluation gives both marked component formulas
on all the indicated pullback curves. -/
theorem kostantPicardFormulas :
    KostantPicardFormulasStatement.{u,v,w,e} := by
  intro k₀ _ X₀ D I _ M N _ _ _ _ _ _ R _ G _ pin eR hgood Θ _ _ τ α β ha U B V V' V'' χ ε K j C
  let F := K.cameralDataOfComparison hgood ha twistedRegularOrbit cameralTwistedFixed
    cameralTwistedRoot cameralTwistedComparison C.comparison C.extension
  refine ⟨⟨F.evaluation, F.normalized, F.root, F.charts⟩, ?_⟩
  intro ev hev he W P₀ _ _ _ s hs E hc J₀ H₀
  have hgk : GoodCharacteristic k₀ (pin.base.map eR) := by
    rwa [GoodCharacteristic, coxeterBound_map]
  let R' := evaluationDatum R (pin.base.map eR)
  have : IsCommMonObj K.centralizer.X := C.comm
  have : Smooth J₀.X.hom := C.lineGroup_smooth D
  have hc₀ : H₀.HasDiscCentre R' :=
    discCentreChart.1 lineArcCentreProof centralFrameEvaluation twistedArcCentre geometricArcCentre
      (L := R') (β := β) K s E D hc hgood hev he cameralDilation twistedTorusChart hs W
  change OnCurves.{u,v,w,e} D E W P₀ s hs J₀ H₀
  exact @pullback_formulas k₀ _ X₀ D I _ M N _ _ _ _ _ _ R _ _ hgk Θ _ _ τ α U C.toral
    E C.J ev he (.ofGm C.scaling) hc W P₀ _ _ _ s hs (C.lineGroup_smooth D) (C.lineGroup_affine D)
    hc₀

end Langlands.Ngo.Hitchin
