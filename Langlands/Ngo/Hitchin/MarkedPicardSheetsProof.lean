import Langlands.Ngo.Hitchin.MarkedPicardSheets
import Langlands.Ngo.Hitchin.InducedReductionAtlasArbitraryOrderProof
import Langlands.Ngo.Hitchin.MarkedClassExtension
import Langlands.Ngo.Hitchin.MarkedSplitCameralProof
import Langlands.Ngo.Hitchin.PicardModelComponentsProof
import Langlands.Ngo.Hitchin.RegularNormFibresProof
import Langlands.Ngo.Hitchin.RegularTorusGeometry
import Langlands.Ngo.Hitchin.SplitComponentInertiaProof
import Langlands.Ngo.Hitchin.TameInertiaNormProof
import Langlands.Ngo.Hitchin.TameSheetLoopProof
import Langlands.Ngo.Hitchin.UnitRestrictionProof
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothBaseChangeProof
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothProof
import Langlands.AlgebraicGeometry.SchemeFiberGeometryLoci
import Langlands.AlgebraicGeometry.ClosedFibreOpenIntegrality

/-! # The marked Picard projections from tame sheets -/

noncomputable section
universe u v w d e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace SemidirectProduct
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.SchemeFiberGeometry
open Langlands.GroupScheme.RelativeIdentityComponent

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

namespace SplitComponent

attribute [local instance] noeth

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
  {D : Type w} [Group D] {Λ : Type e} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  {R : RootDatum Λ M N} (δ : D →* R.Aut)
  {π : T ⟶ C} {F : DeckSections P H (weylAction δ)} {α : SchemeAction H T} {hπ : α.IsInvariant π}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {L : Subgroup (SemidirectProduct R.weylGroup D (weylAction δ)) ×
       Subgroup (SemidirectProduct R.weylGroup D (weylAction δ))}
  (A : SplitComponent X π F α hπ a t r L)
  {I : Type d} [Fintype I] [Fintype L.2]
  {J K V : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2)

local notation "ρ" => MonoidHom.comp (cameralRepresentation δ) (Subgroup.subtype (Prod.snd L))
local notation "Y" => Over.mk (Hitchin.projection X (Over.mk s))
variable [IsAffineHom J.X.hom] [Smooth J.X.hom]
variable {rs : C.left.Opens} [Etale (π.left ∣_ rs)] [Etale P.hom]
  [IsNoetherian (splitCameralCover X P π a).left]
  {J₀ : CommGroupScheme C.left} (T₀ : RegularTorusChart rs π P J₀ M)
  (Z : Q.NeutralNorm (A.fixedAction δ E U b))
  (j : centralizer X J₀ a ⟶ Q.fixedGroup (A.fixedAction δ E U b))
  [GeometricallyConnected (centralizer X J₀ a).X.hom]
  (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
  (hT : T₀.RespectsDeck δ F α hπ)
  (hc : E.IsChartMap (R := R) A.toSplit U b T₀ (j ≫ Q.fixedInclusion (A.fixedAction δ E U b)))
variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
  [IsProper X.hom] [GeometricallyConnected X.hom] [IsFinite π.left] [IsFinite P.hom]
  [IsAffineHom (centralizer X J₀ a).X.hom] [Smooth (centralizer X J₀ a).X.hom]

include hα hF hT hc in
/-- Retain the degree formula of the marked isomorphism in the common neutral
model, so it can be used at other points of the same component. -/
theorem markedDegree (ht : Set.range (t ≫ π.left) ⊆ rs) (x : Over.mk s ⟶ X)
    [IrreducibleSpace (Y).left] [NoetherianSpace (Y).left] [LocallyOfFiniteType (Y).hom]
    [IsAffineHom K.X.hom] [Smooth K.X.hom] [IsAffineHom V.X.hom] [Smooth V.X.hom]
    [IsAffineHom Z.fixed.group.X.hom]
    (hk : NeutralInclusion Z.kernel.inclusion)
    (Aq : ReductionAtlas Y Z.norm) (Ap : ReductionAtlas Y Z.diff)
    (hj : Function.Bijective (picardComponentsMap Y (Z.fixed.factor j))) :
    ∃ e : picardComponents Y (centralizer X J₀ a) ≃+ Representation.Coinvariants ρ,
      ComputesMarkedClasses X R T₀ a x t r (cocharacterProjection e) ∧
      ∀ n, picardComponentsMap Y (Z.fixed.factor j) (cocharacterProjection e n) =
        picardComponentsMap Y Z.norm ((A.degreeRelations E U b Q ρ ht).degree.symm n) := by
  have : IrreducibleSpace (family X (Over.mk s)).left := inferInstanceAs (IrreducibleSpace (Y).left)
  have : NoetherianSpace (family X (Over.mk s)).left := inferInstanceAs (NoetherianSpace (Y).left)
  have := Q.normKernel_affine (A.fixedAction δ E U b)
  have := Z.kernel_smooth
  have := hk.affine
  have : Mono (CommGroupScheme.groupHom (CommGroupScheme.kernelι (Q.fixedNorm (A.fixedAction δ E U b)))).hom.hom :=
    inferInstanceAs (Mono (kernelι (CommGroupScheme.groupHom (Q.fixedNorm (A.fixedAction δ E U b)))).hom.hom)
  have he := DegreeRelations.exact_of_neutral Aq Ap Z.norm_quotient hk Z.relations
  refine ⟨_, A.computes_of_fixedNorm δ E U b Q T₀ (Z.fixed.factor j) Z.norm Z.inc hα hF hT
    (A.chartMap_neutral δ E U b Q T₀ Z j hc) Z.norm_inc ht x he Aq.surjective hj, ?_⟩
  let D₀ := A.degreeRelations E U b Q ρ ht
  let c := D₀.equiv he Aq.surjective
  let l := AddEquiv.ofBijective (picardComponentsMap Y (Z.fixed.factor j)) hj
  intro n
  change l (l.symm (cocharacterProjection c n)) = picardComponentsMap Y Z.norm (D₀.degree.symm n)
  rw [AddEquiv.apply_symm_apply, ← D₀.projection he Aq.surjective, AddEquiv.apply_symm_apply]

end SplitComponent

section

/-- If a map is an isomorphism after base change, its factorization
through the neutral open has the same property. -/
private theorem isIso_factor_baseChange {S T : Scheme.{u}} {K D : CommGroupScheme S}
    [GeometricallyConnected D.X.hom] (N : NeutralModel K) (q : D ⟶ K) (c : T ⟶ S)
    (hq : IsIso ((CommGroupScheme.baseChange c).map q)) :
    IsIso ((CommGroupScheme.baseChange c).map (N.factor q)) := by
  let F := CommGroupScheme.baseChange c
  let p := F.map (N.factor q)
  let j := F.map N.inclusion
  have hj : IsOpenImmersion (CommGroupScheme.groupHom j).hom.hom.left :=
    (N.neutral.baseChange c).isOpenImmersion
  have hm : Mono j := by
    constructor
    intro Z f g h
    exact congrArg Additive.ofMul (GroupScheme.IdentityComponent.hom_ext_of_isOpenImmersion
      (CommGroupScheme.groupHom j) (a := CommGroupScheme.groupHom f)
      (b := CommGroupScheme.groupHom g) (congrArg CommGroupScheme.groupHom h))
  have e : p ≫ j = F.map q := (F.map_comp _ _).symm.trans (congrArg F.map (N.factor_inclusion q))
  change IsIso p
  have : IsIso (F.map q) := hq
  refine ⟨⟨j ≫ inv (F.map q), ?_, ?_⟩⟩
  · rw [← Category.assoc, e, IsIso.hom_inv_id]
  · apply (cancel_mono j).mp
    rw [Category.assoc, e, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

variable (R : BasedDatum.{w,u,u}) {Θ : Type v} [Group Θ] (δ : Θ →* R.datum.Aut)
variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}
  {J J' : CommGroupScheme C.left} {i : J' ⟶ J} {H : RegularTorusChart rs π P J R.X}
  {H' : RegularTorusChart rs π P J' R.X} {k : Type u} [Field k]
  {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {x : Over.mk s ⟶ X} {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
local notation "j" => CategoryTheory.Functor.map (CommGroupScheme.baseChange a.left) i
variable {W : GroupScheme X.left} {F : DeckSections P W (weylAction δ)}
  {α : W.SchemeAction T} {hπ : α.IsInvariant π}

private theorem neutralDeck (h : CompatibleTorusCharts i H' H) (hH : H.RespectsDeck δ F α hπ) :
    H'.RespectsDeck δ F α hπ := by
  intro V A q g χ
  rw [← h _ _, ← h _ _]
  exact hH A q _ χ

variable {L : Subgroup (SemidirectProduct R.datum.weylGroup Θ (weylAction δ)) ×
    Subgroup (SemidirectProduct R.datum.weylGroup Θ (weylAction δ))}
  (A : SplitComponent X π F α hπ a t r L)
  {J₁ : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction A.projection.left J₁)

private theorem neutralFixedMap {I : Type u} [Fintype I] [Fintype L.2] (b : Module.Basis I ℤ R.Y)
    {ev : TorusEvaluation X π P J R.X a} (hev : ev.RespectsDeck δ F α hπ)
    (hex : ev.Extends H) (hc : CompatibleTorusCharts i H' H) :
    let U := PowerCoordinates.canonical J₁ I
    let Q := PowerCoordinates.canonical (PowerCoordinates.power J₁ I) L.2
    E.IsChartMap (R := R.datum) A.toSplit U b H'
      ((j ≫ A.fixedMap δ E U b Q hev) ≫ Q.fixedInclusion (A.fixedAction δ E U b)) := by
  intro U Q V hr l y m
  rw [Category.assoc j, comp_groupHom_comp, A.isChartMap_fixedMap δ E U b Q hev H hex hr l]
  have he : baseChangePointsEquiv a.left J.toGrp V
        (y ≫ (CommGroupScheme.groupHom j).hom.hom) =
      baseChangePointsEquiv a.left J'.toGrp V y ≫ (CommGroupScheme.groupHom i).hom.hom :=
    Adjunction.homEquiv_naturality_right_symm (Over.mapPullbackAdj a.left) y
      (CommGroupScheme.groupHom i).hom.hom
  let B₀ := RegularTorusFrame.ofLift A.toSplit hr l
  exact DFunLike.congr_fun ((congrArg (H.ev B₀) he).trans (hc B₀ _)) _

attribute [local instance] SplitComponent.noeth

private theorem inertiaExponent [Finite R.datum.weylGroup] (hF : F.IsSplitting)
    (g : L.2) (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (y : Spec (.of Ω) ⟶ ComponentDeck.part A.point) (h : y ≫ (A.deck g).asIso.hom.left = y) :
    g ^ Nat.card R.datum.weylGroup = 1 := by
  apply Subtype.ext
  refine MarkedSplitCameralProof.fixed_pow X a π F α hπ hF g.val
    ⟨Ω, inferInstance, inferInstance, y ≫ A.toSplit, ?_, Set.subset_univ _⟩
  rw [Category.assoc, ← A.deck_comm g, ← Category.assoc, h]

end

attribute [local instance] NeutralKernel.Support.Disc.smoothModel
  NeutralKernel.Support.Disc.affineModel SplitComponent.noeth

set_option maxHeartbeats 4500000 in
/-- Compare the two marked projections using the norm atlases, the inertia
of the marked component and the loop calculation on a single sheet. -/
theorem markedPicardSheets : MarkedPicardSheetsStatement.{u,v,w,e} := by
  intro R Θ _ _ _ δ B X _ _ _ T C P rs π _ _ _ _ _ _ J J' _ _ _ i hi H H' W F α hπ hα hF hH hc
    k _ _ s a x t r hord hx ht _ L _ A hsheet K _ _
  have hreg : Set.range (t ≫ π.left) ⊆ (rs : Set _) := by
    rw [ht]
    rintro _ ⟨z, rfl⟩
    change z ∈ regularAt X rs a x
    rw [hx]
    trivial
  let Y : Over (Spec (.of k)) := Over.mk (projection X (Over.mk s))
  let O : Y.left.Opens := regularOpen X rs a
  have hne := A.regular_nonempty δ hreg
  have : SmoothOfRelativeDimension 1 Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst s X.hom))
  have : GeometricallyConnected Y.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.fst s X.hom))
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.fst s X.hom))
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth 1 Y.hom
  have : GeometricallyIntegral Y.hom :=
    Langlands.AlgebraicGeometry.geometricallyIntegral_of_smooth_geometricallyConnected Y.hom
  have : IsIntegral Y.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.hom
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian Y.hom
      __ := QuasiCompact.compactSpace_of_compactSpace Y.hom }
  have : IrreducibleSpace (family X (Over.mk s)).left := inferInstanceAs (IrreducibleSpace Y.left)
  have : NoetherianSpace (family X (Over.mk s)).left := inferInstanceAs (NoetherianSpace Y.left)
  have hdim : topologicalKrullDim Y.left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension Y.hom 1
  have := centralizer_smooth X J a
  have := centralizer_smooth X J' a
  have : IsAffineHom (centralizer X J a).X.hom :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback J.X.hom a.left) ‹IsAffineHom J.X.hom›
  -- The regular open controls both the neutral inclusion and the support of the boundary.
  have good : ∀ y ∈ O, ConnectedSpace (residueFiber (centralizer X J a).toGrp y).X.left := by
    intro y hy
    have hf : GeometricallyConnected ((centralizer X J a).X.hom.fiberToSpecResidueField y) := by
      apply (geometricallyConnected_fiberBaseChange_iff
        (IsPullback.of_hasPullback J.X.hom a.left) y).mpr
      exact (geometricallyConnected_fiberBaseChange_iff (isPullback_morphismRestrict J.X.hom rs).flip
        ⟨a.left y, hy⟩).mp
          ((GeometricallyConnected.iff_geometricallyConnected_fiber _).mp H.geometricallyConnected _)
    exact GeometricallyConnected.connectedSpace_of_subsingleton
      ((centralizer X J a).X.hom.fiberToSpecResidueField y)
  let j := (CommGroupScheme.baseChange a.left).map i
  have hn : NeutralInclusion j :=
    ⟨hdim, RelativeIdentityComponent.smoothBaseChange _ J.toGrp ‹Smooth J.X.hom›
      J'.toGrp (CommGroupScheme.groupHom i) hi _ a.left, O, hne, good⟩
  have : IsAffineHom (centralizer X J' a).X.hom := hn.affine
  obtain ⟨_, _, hj, _, _⟩ := RelativeIdentityComponent.smoothStructure.1 C.left J.toGrp
    ‹Smooth J.X.hom›
  have : GeometricallyConnected J'.X.hom := hi.geometricallyConnected hj
  have : GeometricallyConnected (centralizer X J' a).X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd J'.X.hom a.left))
  obtain ⟨ev, hev, hex, hs⟩ := hsheet
  -- Construct the induced torus and its neutral norm presentation.
  have hcurve := A.curve hreg
  have := hcurve.finite
  have := hcurve.flat
  have := hcurve.presentation
  have := hcurve.onto
  obtain ⟨D, haf, hsm, ⟨E⟩⟩ := UnitRestriction.unitRestrictionStatement_holds A.projection.left
  have := E.geometricallyConnected
  have : Finite (SemidirectProduct R.datum.weylGroup Θ (weylAction δ)) :=
    Finite.of_equiv (R.datum.weylGroup × Θ) SemidirectProduct.equivProd.symm
  let _ := Fintype.ofFinite L.2
  let I := ULift.{u} (Fin (Module.finrank ℤ R.Y))
  let b : Module.Basis I ℤ R.Y := (Module.finBasis ℤ R.Y).reindex Equiv.ulift.symm
  let U := PowerCoordinates.canonical D I
  let Q := PowerCoordinates.canonical (PowerCoordinates.power D I) L.2
  let ρ := (cameralRepresentation δ).comp L.2.subtype
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have := A.etale rs
  have hconn := regularNormFibres E A.deck U b ρ Q O (A.torsor hα hF)
  obtain ⟨Z⟩ := tameInertiaNorm Y E A.deck U b ρ Q (Nat.card R.datum.weylGroup) hord
    (inertiaExponent R δ A hF)
  obtain ⟨⟨Aq⟩, ⟨Ap⟩⟩ := inducedReductionAtlasArbitraryOrder.{u,max u v w,u,u}
    Y hcurve E A.deck U b ρ Q O hne (A.torsor hα hF) Z
  have hF₀ := Z.neutral_fixed hdim hne (fun y hy => (hconn y hy).1)
  have hK₀ := Z.neutral_kernel hdim hne (fun y hy => (hconn y hy).2)
  have := U.affine
  have := U.smooth
  have := Q.affine
  have := Q.smooth
  have := hF₀.affine
  -- Carry the marked equivalence and its degree identity into every disc calculation.
  let f := j ≫ A.fixedMap δ E U b Q hev
  have hchart : E.IsChartMap (R := R.datum) A.toSplit U b H'
      (f ≫ Q.fixedInclusion (A.fixedAction δ E U b)) :=
    neutralFixedMap R δ A E b hev hex hc
  have hiso := A.isIso_regular_of_chartMap δ E U b Q H' hα hF hreg f hchart
  have hbij := picardModelComponents Y (Z.fixed.factor f) O hne
    (isIso_factor_baseChange Z.fixed f _ hiso)
  obtain ⟨e, he, hq⟩ := A.markedDegree δ E U b Q H' Z f hα hF (neutralDeck R δ hc hH)
    hchart hreg x hK₀ Aq Ap hbij
  let S : NeutralKernel.Support (X := Y) (centralizer X J a) :=
    { bad := (O : Set Y.left)ᶜ
      fin := O.isOpen.finite_compl_of_topologicalKrullDim_le_one hdim hne
      closed := fun v => O.isOpen.isClosed_singleton_of_mem_compl hdim hne v.property
      good := fun y hy => good y (Set.notMem_compl_iff.mp hy) }
  obtain ⟨_, closed, surj, stab, gen⟩ := splitComponentInertia X rs π F α hπ hα hF a t r hreg L A
  let v : A.exceptional rs → S.bad := fun y => ⟨A.projection.left y.val, y.property⟩
  have hv : Function.Surjective v := by
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, he⟩ := surj hz
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  let d : ∀ y, S.Disc (v y) := fun y =>
    Classical.choice (NeutralKernel.Support.Disc.nonempty (D := S) (v := v y))
  let σ := fun y : A.exceptional rs => (A.weylInertiaAt y.val).subtype
  have hgen : L.1 = ⨆ y, (inl.comp (σ y)).range := by
    simpa only [σ, ← MonoidHom.map_range, Subgroup.range_subtype] using gen
  let C₀ := Over.mk (A.projection.left ≫ Y.hom)
  have : IsIntegral C₀.left := hcurve.integral
  have : IsProper C₀.hom := hcurve.proper
  have : SmoothOfRelativeDimension 1 C₀.hom := hcurve.smooth
  have localClass (y : A.exceptional rs) :
      ∃ val : (d y).loops (centralizer X J a) →* Multiplicative (cocharacterRep R (σ y)).Coinvariants,
        HasIntegralBoundary.{u,w,max u w,e} R (σ y) ((d y).model (centralizer X J a)) val ∧
        (d y).ComputesLoopClasses j (cocharacterRep R (σ y)) val (cocharacterProjection e) := by
    have hy := closed _ y.property
    have hσ : (σ y).range = A.weylInertiaAt y.val := Subgroup.range_subtype _
    have sheet := hs E U b Q Z S y hy (stab _ y.property) y.property (d y)
    rw [← hσ] at sheet
    exact tameSheetLoop Y C₀ A.projection S (v y) (d y) y.val hy rfl E A.deck U R b ρ Q Z j
      (A.fixedMap δ E U b Q hev) (cocharacterProjection e) (σ y) hbij.1 hq sheet
  choose val hboundary hclass using localClass
  exact markedPicardFormulas hc _ _ e he
    (S.dualImage_of_loops hn R δ L v hv d σ hgen val hboundary K e hclass)

end Langlands.Ngo.Hitchin
