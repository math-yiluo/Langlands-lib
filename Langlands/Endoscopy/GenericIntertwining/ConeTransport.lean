import Langlands.Endoscopy.GenericIntertwining.PositiveDomain
import Langlands.Global.AdelicEisensteinRegularityAmbientTransport
import Langlands.Representation.Exponents.ArbitraryParabolicLeviReparametrization
import Langlands.GroupScheme.RepresentedSubgroupTransport

/-! # Transport of positive lines to the conjugated Levi -/

set_option maxHeartbeats 4000000
noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.ActualCommonLeviV3
open Aubert.General Induction DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor UnramifiedOperatorFamily
open CompactInduction

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

open StandardIntertwining DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison
open DynamicCommonLeviPresentationReduction DynamicCommonLeviPresentations
open Langlands.GroupScheme.MatrixRepresentation

attribute [local instance]
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

variable {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (E : G ≅ G) (h : Dynamic.centralizer (χ ≫ E.hom) = Dynamic.centralizer ψ)

namespace SourceCone

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem comap_eq (h : Dynamic.centralizer (χ ≫ E.hom) = Dynamic.centralizer ψ) : (Dynamic.centralizer ψ).comap E.hom = Dynamic.centralizer χ := by
  rw [← h]
  exact (Dynamic.centralizer_eq_comap_of_iso χ E).symm

/-- The isomorphism of centralizer schemes induced by the ambient isomorphism. -/
def leviIso (h : Dynamic.centralizer (χ ≫ E.hom) = Dynamic.centralizer ψ) :
    parameterScheme χ ≅ parameterScheme ψ :=
  (Dynamic.Affine.isRepresentedBy_centralizerHom χ).isoOfComap
    (Dynamic.Affine.isRepresentedBy_centralizerHom ψ) E (comap_eq E h)

omit [LocallyOfFiniteType G.X.hom] in
theorem leviIso_comp : (leviIso E h).hom ≫ Dynamic.Affine.centralizerHom ψ =
    Dynamic.Affine.centralizerHom χ ≫ E.hom :=
  SubgroupFunctor.IsRepresentedBy.isoOfComap_hom_comp _ _ _ _

variable (c : SourceCone χ χ)

/-- Transport the split component with its torus and source cocharacter.
The parabolic is presented using the transported maximal split torus. -/
def transport (c : SourceCone χ χ) (h : Dynamic.centralizer (χ ≫ E.hom) = Dynamic.centralizer ψ) :
    SourceCone ψ (χ ≫ E.hom) := by
  let e := leviIso E h
  let r := (c.data.r.compAmbientIso E).leviIsoComp e.symm
  have hl : (e.inv ≫ c.data.l) ≫ c.data.p ≫ E.hom = Dynamic.Affine.centralizerHom ψ := by
    rw [Category.assoc, ← Category.assoc c.data.l, c.data.levi_comp,
      ← leviIso_comp E h]
    exact e.inv_hom_id_assoc _
  let a := c.a ≫ e.hom
  have ha : IsSplitComponent a := c.component.comp_iso e
  let d := parabolicDataOnTorus ψ (χ ≫ E.hom) c.reductive h ha r hl
  refine ⟨c.reductive, c.T, a, ha, d, c.source, ?_⟩
  dsimp only [a, e]
  rw [Category.assoc, leviIso_comp, ← Category.assoc c.a, ← Category.assoc, c.source_eq]

omit [LocallyOfFiniteType G.X.hom] in
theorem roots_transport : (c.transport E h).roots = c.roots := by
  change {α | α ∈ relativeRoots ((c.a ≫ (leviIso E h).hom) ≫ Dynamic.Affine.centralizerHom ψ) ∧
    0 < latticePairing c.T α c.source} = c.roots
  rw [Category.assoc, leviIso_comp, ← Category.assoc, relativeRoots_comp_iso]
  rfl

omit [LocallyOfFiniteType G.X.hom] in
/-- The Weyl forms are identical on the retained abstract split torus. -/
theorem form_transport : (c.transport E h).form = c.form := by
  let d₀ := c.data
  let a := c.a
  have : Finite (relativeWeylGroup d₀.r.data.i) :=
    c.reductive.finite_relativeWeylGroup d₀.r.data.i d₀.r.isCompatible.maximalSplit
  let : Fintype (relativeWeylGroup d₀.r.data.i) := Fintype.ofFinite _
  let : Mono d₀.r.data.i.hom.hom.left := d₀.r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom d₀.r.data.f).hom.hom.left := by
    let := d₀.r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := d₀.r.isCompatible.levi.isClosedSubgroup.mono
    let := d₀.r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ d₀.l ≫ d₀.p).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ d₀.l.hom.hom.left ≫ d₀.p.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) d₀.r.isCompatible.factor_comp)
  let : Mono (d₀.r.data.i ≫ E.hom).hom.hom.left :=
    (d₀.r.isCompatible.maximalSplit.comp_iso E).isSplitSubtorus.mono
  have : Finite (relativeWeylGroup (d₀.r.data.i ≫ E.hom)) :=
    c.reductive.finite_relativeWeylGroup _ (d₀.r.isCompatible.maximalSplit.comp_iso E)
  let : Fintype (relativeWeylGroup (d₀.r.data.i ≫ E.hom)) := Fintype.ofFinite _
  exact Langlands.Global.weylInducedCharacterForm_comp_ambientIso E d₀.r.data.i
    c.component.1.1.1 d₀.r.isCompatible.maximalSplit.isSplitSubtorus.1 d₀.r.data.f

end SourceCone

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace TorusLine

variable (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ))
    (e : parameterScheme χ ≅ parameterScheme ψ)

/-- Carry the starting character and the whole complex direction by the
inverse isomorphism on rational points and on their valuation image. -/
def transport : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ) :=
  ⟨rationalUnramifiedCharacterRestrict e.inv Y.start,
    Y.direction.comp (rationalValuationImageMap e.inv).toAdditive⟩

theorem transport_apply (z : ℂ) (g : rationalPoints (parameterScheme ψ)) :
    ((Y.transport e).point z).val g = (Y.point z).val (rationalPoints.map e.inv g) := by
  apply Units.ext
  rw [eval, eval]
  change (Y.start.val (rationalPoints.map e.inv g) : ℂ) * Complex.exp
      (-(z * Y.direction (Additive.ofMul (rationalValuationImageMap e.inv
        (rationalValuationImageProjection (parameterScheme ψ) g)))) * _) = _
  rw [rationalValuationImageMap_projection]

theorem increment_transport (g : rationalPoints (parameterScheme ψ)) :
    (Y.transport e).increment.val g = Y.increment.val (rationalPoints.map e.inv g) := by
  have t := Y.transport_apply e (0 + 1)
  rw [point_add_one, point_add_one, point_zero, point_zero] at t
  exact mul_left_cancel (a := Y.start.val (rationalPoints.map e.inv g)) (t g)

theorem slope_transport {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsSplitTorus T.toGrp) (a : T.toGrp ⟶ parameterScheme χ) :
    (Y.transport e).slope hT (a ≫ e.hom) = Y.slope hT a := by
  unfold slope
  congr 1
  apply MonoidHom.ext
  intro g
  change (Y.transport e).increment.val (rationalPoints.map (a ≫ e.hom) g) =
    Y.increment.val (rationalPoints.map a g)
  rw [increment_transport, ← RationalPointFamily.rationalPoints_map_comp_apply,
    Category.assoc, e.hom_inv_id, Category.comp_id]

end TorusLine

/-- One positive source line supplies positive lines at all conjugate middle Levis. -/
theorem SourceCone.Positive.transport {c : SourceCone χ χ}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    (hY : c.Positive Y) : (c.transport E h).Positive (Y.transport (leviIso E h)) := by
  unfold Positive
  rw [roots_transport, form_transport]
  change (Y.transport (leviIso E h)).slope c.component.1.1.1 (c.a ≫ (leviIso E h).hom) ∈ _
  rw [TorusLine.slope_transport]
  exact hY

open ClassicalTable SignedPermutation Filter

namespace TorusLine

/-- The direction is chosen once at the original source. -/
def Positive (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)) :
    Prop := ∃ c : SourceCone χ χ, c.Positive Y

theorem exists_positive_source (hG : IsConnectedReductive G)
    (x : unramifiedCharacters (normCharacters χ)) :
    ∃ Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ),
      Y.point 0 = x ∧ Y.Positive := by
  obtain ⟨c⟩ := SourceCone.nonempty (χ := χ) hG rfl
  obtain ⟨Y, hY, hp⟩ := c.exists_positive x
  exact ⟨Y, hY, c, hp⟩

/-- Reindex the source line by the representative carrying its Levi to the middle one. -/
def atLift (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ))
    (a : Lift (datum χ) (datum ψ))
    (ha : Dynamic.centralizer (moved χ a.rep) = Dynamic.centralizer ψ) :
    TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ) :=
  Y.transport (SourceCone.leviIso (G.innerIso a.rep) ha)

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {s t e : cocharacterLattice S} {m : ℕ}
    {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {r : Root m}
    (C : CompactModel i) (a : Lift (datum χ) (datum ψ)) (b : Lift (datum ψ) (datum ξ))
    (P : Positions i s t e χ ψ ξ a.rep b.rep) (A : SmoothRep.{0, u, uV} ℂ (levi ψ))

/-- For every maximal move from this source, the canonical reindexing
meets the initial region of the full presentation eventually on the same
filter. The threshold may depend on the move and the inducing data. -/
theorem Positive.eventually_initial
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    (hY : Y.Positive)
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength) :
    ∀ᶠ z in naturals,
      (Y.atLift a (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩)).point z ∈
        (CompactModel.ContinuedStep.fullStart hadm hfin
          (CompactModel.ContinuedStep.hasInterior (C := C) (a := a) (b := b) (P := P)
            H move hadm hfin)).initial := by
  obtain ⟨c, hp⟩ := hY
  have ha := centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩
  exact C.eventually_tripleDomain a b P A _ _ (hp.transport (G.innerIso a.rep) ha) H move hadm hfin

end TorusLine

end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
