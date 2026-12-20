import Langlands.Endoscopy.Weighted.CoverIntegral
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.Reductive.RootKernelCenter
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen

/-! # Hyperspecial and torus measures for the central covering -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RationalLie

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}

/-- Reduction in coordinates on the given model, including the integral subgroup,
first congruence subgroup and reduction of every integral section. -/
structure ModelReduction (M : LocalFieldIntegralModel F G) where
  data : SmoothReduction 𝓂[F] (rationalPoints G) (Lie.AffinePoints M.specialFibre 𝓀[F])
  integral : data.integral.toSubgroup = M.integralPoints
  first : data.first.toSubgroup = M.congruenceSubgroup
  reduction : ∀ x : M.integralSections, ∀ hx : M.integralPointMap x ∈ data.integral,
    data.red ⟨M.integralPointMap x, hx⟩ =
      AffineWeil.sectionsCoeffEquiv 𝓀[F] M.specialFibre (M.reduction x)

namespace ModelReduction

theorem mass (g : ModelReduction M) : groupHaar M g.data.integral = 1 := by
  change groupHaar M (g.data.integral.toSubgroup : Set (rationalPoints G)) = 1
  rw [g.integral, groupHaar_self]

end ModelReduction

local instance residueFinite : Fintype 𝓀[F] := Fintype.ofFinite _

/-- One central torus and three compatible reductions for the entire family
of covering charts. The map on geometric residue points is computed from
the two morphisms of integral models. -/
structure CoverReduction (i : H ⟶ G) (M : LocalFieldIntegralModel F G)
    (N : LocalFieldIntegralModel F H) where
  Z : GroupScheme (Spec (CommRingCat.of F))
  [affZ : IsAffineHom Z.X.hom]
  [ftZ : LocallyOfFiniteType Z.X.hom]
  torus : IsTorus Z
  z : Z ⟶ G
  central : IsCentral z
  closed : IsClosedSubgroup z
  lie : ∀ X : Space G, X ∈ LinearMap.range (Lie.targetMapLinear z F) ↔
    ∀ Y : Space G, ⁅X, Y⁆ = 0
  O : LocalFieldIntegralModel F Z
  reductive : IsReductive O.group
  iz : O.Hom M z
  ih : N.Hom M i
  g : ModelReduction M
  zmodel : ModelReduction O
  h : ModelReduction N
  iso : ResidueIsogeny (AlgebraicClosure 𝓀[F]) M.specialFibre O.specialFibre N.specialFibre
  residue : ∀ a b, iso.product (a,b) =
    (a ≫ iz.specialFibreMap.hom.hom) * (b ≫ ih.specialFibreMap.hom.hom)
  f : rationalPoints Z × rationalPoints H →* rationalPoints G
  prod : ∀ a b, f (a,b) = rationalPoints.map z a * rationalPoints.map i b
  fibers : EtaleProductFibers 𝓂[F] g.data zmodel.data h.data f

attribute [instance] CoverReduction.affZ CoverReduction.ftZ

namespace CoverReduction

variable (A : CoverReduction i M N)

omit [LocallyOfFiniteType H.X.hom] in
theorem continuous : Continuous A.f := by
  have hz : Continuous (rationalPoints.map A.z) := continuous_rationalPointMap F A.z.hom.hom
  have hi : Continuous (rationalPoints.map i) := continuous_rationalPointMap F i.hom.hom
  convert (hz.comp continuous_fst).mul (hi.comp continuous_snd) using 1
  exact funext fun x => A.prod x.1 x.2

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
theorem center (Y : Space G) (a : rationalPoints G) (b : rationalPoints A.Z) :
    a * rationalPoints.map A.z b * a⁻¹ ∈ stabilizer (rationalPoints G) Y := by
  have hc : Commute (rationalPoints.map A.z b) a := commute_of_mem_center (A.central _ b) a
  rw [← hc.eq, mul_assoc, mul_inv_cancel, mul_one, mem_stabilizer_iff]
  apply Lie.adjoint_eq_self_of_mem_scheme_center
  rw [AffineWeil.sectionsCoeffEquiv_target]
  exact A.central _ _

end CoverReduction

/-- The infinitesimal centralizer in the Lie algebra of the cover. -/
abbrev commutant (X : Space H) := LinearMap.ker (LieAlgebra.ad F _ X)

/-- Lie product convention at one chart. The exponential of the source
torus is taken in the covering group. In the target stabilizer the
coordinates are transported by the conjugated central product. -/
structure CoverTorusMeasures (A : CoverReduction i M N) (Y : Space G) (X : Space H)
    (a : rationalPoints G) (dt : Measure (stabilizer (rationalPoints G) Y))
    (ds : Measure (stabilizer (rationalPoints H) X)) where
  dx : Measure (Space A.Z)
  dy : Measure (commutant X)
  [hx : dx.IsAddHaarMeasure]
  [hy : dy.IsAddHaarMeasure]
  ez : MeasuredExponential dx (groupHaar A.O)
  es : MeasuredExponential dy ds
  et : MeasuredExponential (dx.prod dy) dt
  graphZ : ∀ b ∈ ez.exp.source, IsLieExponential A.Z b (ez.exp b)
  graphS : ∀ c ∈ es.exp.source, IsLieExponential H c.val (es.exp c).val
  product : ∀ b ∈ ez.exp.source, ∀ c ∈ es.exp.source, (b,c) ∈ et.exp.source →
    (et.exp (b,c)).val = a * (rationalPoints.map A.z (ez.exp b) *
      rationalPoints.map i (es.exp c).val) * a⁻¹

private theorem pointNonarch (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] :
    NonarchimedeanGroup (rationalPoints G) := by
  refine { is_nonarchimedean := ?_ }
  intro U hU
  obtain ⟨K, _, hKU⟩ := (Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (rationalPoints G)).mp (Langlands.BruhatTits.rationalPoint_isLocallyProfinite F G) |>.2 U hU
  exact ⟨K, hKU⟩

private theorem completeIntegers (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : IsAdicComplete 𝓂[F] 𝒪[F] := by
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  let : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
  infer_instance

private theorem orbitRegular {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [LocallyCompactSpace L] [T2Space L] [SecondCountableTopology L] [MeasurableSpace L]
    [BorelSpace L] {dg : Measure L} {T : Subgroup L} (m : OrbitMeasure dg T) : m.dh.Regular := by
  let : SecondCountableTopology T := m.closed.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace T := m.closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨K,hK,h1⟩ := exists_compact_mem_nhds (1 : T)
  exact Measure.regular_of_isMulLeftInvariant hK ⟨1, mem_interior_iff_mem_nhds.mpr h1⟩
    hK.measure_lt_top.ne

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem addGroup (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    IsTopologicalAddGroup (Space G) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  exact IsModuleTopology.isTopologicalAddGroup F _

omit [LocallyOfFiniteType H.X.hom] in
private theorem commutantSigma [Smooth H.X.hom] (X : Space H) :
    SigmaCompactSpace (commutant X) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : SecondCountableTopology F :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have : IsModuleTopology F (Space H) := ⟨rfl⟩
  let b := Module.finBasis F (Space H)
  let e : Space H ≃ₜ (Fin (Module.finrank F (Space H)) → F) :=
    { b.equivFun.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  have : T2Space (Space H) := e.isEmbedding.t2Space
  have : SecondCountableTopology (Space H) := e.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (Space H) := e.isOpenEmbedding.locallyCompactSpace
  exact (isClosed_eq (IsModuleTopology.continuous_of_linearMap (LieAlgebra.ad F _ X))
    (continuous_const (y := (0 : Space H)))).sigmaCompactSpace

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
/-- The integral models and the Lie measure convention yield the quotient
normalization used for one covering representative. -/
theorem CoverReduction.normalized [Smooth H.X.hom] (A : CoverReduction i M N) (hN : IsReductive N.group)
    (Y : Space G) (X : Space H) (a : rationalPoints G)
    (m : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) Y))
    (n : OrbitMeasure (groupHaar N) (stabilizer (rationalPoints H) X))
    (E : CoverTorusMeasures A Y X a m.dh n.dh) :
    NormalizedHaar.{u,u,u,u,u,u} (rationalPoints.map i) (stabilizer (rationalPoints G) Y)
      (stabilizer (rationalPoints H) X) a m.ν n.ν := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_t2Space F H
  let := rationalPoint_t2Space F A.Z
  let := rationalPoint_secondCountableTopology F G
  let := rationalPoint_secondCountableTopology F H
  let := rationalPoint_secondCountableTopology F A.Z
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_locallyCompactSpace F H
  let := rationalPoint_locallyCompactSpace F A.Z
  let := pointNonarch H
  let := pointNonarch A.Z
  let := completeIntegers F
  let := addGroup A.Z
  let := addGroup H
  let := commutantSigma X
  let := E.hy
  let hz : IsConnectedReductive A.O.specialFibre :=
    A.reductive.isConnectedReductive_baseChange (IntegralModel.residueBaseMap ↥𝒪[F])
  let hh : IsConnectedReductive N.specialFibre :=
    hN.isConnectedReductive_baseChange (IntegralModel.residueBaseMap ↥𝒪[F])
  refine ⟨{
    closedT := m.closed
    closedS := n.closed
    R := ↥𝒪[F]
    I := 𝓂[F]
    k := 𝓀[F]
    K := AlgebraicClosure 𝓀[F]
    G₀ := M.specialFibre
    Z₀ := A.O.specialFibre
    H₀ := N.specialFibre
    smoothZ := hz.smooth
    connZ := hz.connectedSpace
    smoothH := hh.smooth
    connH := hh.connectedSpace
    iso := A.iso
    Z := rationalPoints A.Z
    g := A.g.data
    zmodel := A.zmodel.data
    h := A.h.data
    dg := groupHaar M
    dz := groupHaar A.O
    dh := groupHaar N
    massG := A.g.mass
    massZ := A.zmodel.mass
    massH := A.h.mass
    f := A.f
    continuous := A.continuous
    fibers := A.fibers
    i := rationalPoints.map A.z
    prod := A.prod
    center := A.center Y a
    dt := m.dh
    ds := n.dh
    regT := orbitRegular m
    regS := orbitRegular n
    compatible := m.compat
    compatible' := n.compat
    X := Space A.Z
    Y := commutant X
    dx := E.dx
    dy := E.dy
    haarX := E.hx
    haarY := E.hy
    ez := E.ez
    es := E.es
    et := E.et
    exp_prod := ?_ }⟩
  intro b hb c hc hbc
  rw [A.prod, E.product b hb c hc hbc]

end RationalLie
end Langlands.Endoscopy.Weighted
