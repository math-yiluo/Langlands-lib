import Langlands.Endoscopy.CoTempered.FlagNormalized
import Langlands.Representation.Intertwining.PQIntegralIdentificationGroup

/-! # The nested parabolic and its two radicals in the flag diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General Jacquet.Localization
open scoped Pointwise

universe g r t
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Series
variable {G : Type g} [Group G] {P M N L U Q : Subgroup G}

/-- Inside any subgroup containing the Levi, the original projection
gives a decomposition of the intersection with the parabolic. -/
theorem split_inside (h : IsSemidirectDecomposition P M N) (hM : M ≤ L) :
    IsSemidirectDecomposition (P.subgroupOf L) (M.subgroupOf L) (N.subgroupOf L) := by
  refine ⟨fun _ hx => h.levi_le hx, fun _ hx => h.unipotent_le hx, ?_, ?_⟩
  · apply Subgroup.le_normalizer_iff.mpr
    intro p hp x hx
    exact (Subgroup.le_normalizer_iff.mp h.le_normalizer) p.val hp x.val hx
  · apply Subgroup.isComplement_iff_existsUnique_inv_mul_mem.mpr
    intro p
    let q : P := ⟨p.val.val,p.property⟩
    let m := h.projection q
    refine ⟨⟨⟨⟨m.val,hM m.property⟩,h.levi_le m.property⟩,m.property⟩,
      h.projection_inv_mul_mem q,?_⟩
    intro n hn
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : M => (z : G))
      ((h.projection_eq_iff q ⟨n.val.val.val,n.property⟩).mpr hn).symm

theorem split_radical (h : IsSemidirectDecomposition Q L U)
    (hP : N ≤ Q) (hU : U ≤ N) : (N : Set G) = (L ⊓ N : Subgroup G) * (U : Set G) := by
  ext x
  constructor
  · intro hx
    let p : Q := ⟨x,hP hx⟩
    let m := h.projection p
    have hu := h.projection_inv_mul_mem p
    have hm : m.val ∈ N := by
      have ht := N.mul_mem hx (N.inv_mem (hU hu))
      change x * (m.val⁻¹ * x)⁻¹ ∈ N at ht
      rwa [mul_inv_rev,inv_inv,mul_inv_cancel_left] at ht
    exact ⟨m.val,⟨m.property,hm⟩,_,hu,mul_inv_cancel_left _ _⟩
  · rintro ⟨y,hy,u,hu,rfl⟩
    exact N.mul_mem hy.2 (hU hu)

variable [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {K : OpenSubgroup G} {S : Type t} (A : Series.{g,r,t} S K)
  {T : Type*} (B : Series.{g,r} T K)

theorem outerOfLimit (hU : A.D.N ≤ B.D.N) (hn : IsLimitOfCompactSubgroups B.D.N) :
    OuterParabolic A.D.P A.D.M A.D.N where
  split := A.D.split
  closedLevi := A.closedLevi
  closedRadical := A.D.closed
  continuous := A.projection
  unimodular := isUnimodularModulus_of_isLimitOfCompactSubgroups _ _
    (IntegralIdentification.isLimitOfCompactSubgroups_of_le hU A.D.closed hn)

def refinementOfLimit (hP : B.D.P ≤ A.D.P) (hM : B.D.M ≤ A.D.M) (hU : A.D.N ≤ B.D.N)
    (hn : IsLimitOfCompactSubgroups B.D.N) : Refinement (A.outerOfLimit B hU hn) where
  P := B.D.P
  M := B.D.M
  N := B.D.N
  split := B.D.split
  closed := B.D.closed
  unimodular := isUnimodularModulus_of_isLimitOfCompactSubgroups _ _ hn
  parabolic_le := hP
  levi_le := hM
  innerSplit := split_inside B.D.split hM
  radical := split_radical A.D.split (B.D.split.unipotent_le.trans hP) hU

end Series
end Langlands.Endoscopy.CoTempered.MainDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open BruhatTits.DynamicUnipotentContainment Jacquet.Localization

universe u v w
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}
  {labels : Fin N → Coordinate b k} {ρ : MatrixRepresentation G (Fin N)}

namespace FlagSeries
attribute [local instance] affine finiteType monoSplit monoFactor

/-- Contraction by the split component cocharacter contains any compact
set of the rational flag radical in a compact open subgroup. -/
theorem radicalLimit (X : FlagSeries.{u,v} G b k) (C : FlagCompact G) :
    IsLimitOfCompactSubgroups (X.series C).D.N := by
  change IsLimitOfCompactSubgroups (SubgroupFunctor.range (X.r.radicalHom ≫ X.p)).rationalPoints
  rw [X.r.range_comp_radical_eq X.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom]
  intro S hS
  obtain ⟨W,hW,hSW⟩ := exists_compactOpenSubgroup
    (CommGroupScheme.groupHom X.r.splitComponentCocharacter ≫ X.a ≫ X.l ≫ X.p) S hS
  exact ⟨W.toSubgroup,hW,hSW⟩

end FlagSeries

namespace FlagTorus.Frame.Rectangle
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}

variable (H : Rectangle.{u,v,w} D hG π C e pos inj)
  (J : H.diagram.upper.Images e)

local notation "Y" => H.diagram
local notation "N₀" => H.diagram.P₀.D.N
local notation "M₀" => H.diagram.P₀.D.M

theorem lowerLimit : IsLimitOfCompactSubgroups (N₀) :=
  (D.node hG π (FlagRanks.Pair.bottom labels e pos inj).source).radicalLimit C

theorem outer (hU : J.I.D.N ≤ (N₀)) : OuterParabolic J.I.D.P J.I.D.M J.I.D.N :=
  J.I.outerOfLimit (Y).P₀ hU H.lowerLimit

/-- The actual lower flag is the refinement. Both Levi actions are
the ones attached to the lifts of the two corresponding integrals. -/
def reflection (hU : J.I.D.N ≤ (N₀)) (hP : (Y).P₀.D.P ≤ J.I.D.P) (hM : (M₀) ≤ J.I.D.M)
    (hw : J.w.rep = D.g)
    (hp : J.I.D.M ⊓ (N₀) ≤ movedRadical (N₀) D.g)
    (ho : Disjoint J.I.D.N (movedRadical (N₀) D.g)) :
    Reflection (H.outer J hU) where
  fine := J.I.refinementOfLimit (Y).P₀ hP hM hU H.lowerLimit
  w := D.g
  maximal x := by rw [← hw]; exact J.w.carries x
  refined x := (Y).bottom.change.w.carries x
  positive := hp
  opposite := ho

open MeasureTheory

theorem maximal_rightInvariant (hU : J.I.D.N ≤ (N₀))
    [MeasurableSpace J.I.D.N] [BorelSpace J.I.D.N]
    (ν : Measure J.I.D.N) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  let := J.I.D.closed.locallyCompactSpace
  let : SecondCountableTopology J.I.D.N :=
    (_root_.Topology.IsEmbedding.subtypeVal
      (p := fun x : rationalPoints G => x ∈ J.I.D.N)).secondCountableTopology
  have h := IntegralIdentification.isLimitOfCompactSubgroups_of_le hU J.I.D.closed H.lowerLimit
  have cover := CorrectedFiltration.exists_compactOpen_mem_of_isLimitOfCompactSubgroups J.I.D.N h
  exact (Haar.compactOpenCoverUnimodularity cover).1 ν

end FlagTorus.Frame.Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed

open MeasureTheory Filter _root_.Topology
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Langlands.Endoscopy.LocalFactor
open Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)
  (J : H.diagram.upper.Images e)
  [MeasurableSpace J.I.D.N] [BorelSpace J.I.D.N]
  (ν : Measure J.I.D.N) [ν.IsHaarMeasure]
  (ψ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
  {d : ℕ} (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
  (inv : rationalPoints G → InversionFields X.ψF)

local notation "Y" => H.diagram

/-- The normalization comparison with the maximal and refined subgroups
read directly from the two standard modules. -/
def nestedComparison
    (hU : J.I.D.N ≤ (Y).P₀.D.N) (hP : (Y).P₀.D.P ≤ J.I.D.P) (hM : (Y).P₀.D.M ≤ J.I.D.M)
    (hw : J.w.rep = D.g)
    (hp : J.I.D.M ⊓ (Y).P₀.D.N ≤ movedRadical (Y).P₀.D.N D.g)
    (ho : Disjoint J.I.D.N (movedRadical (Y).P₀.D.N D.g))
    (hc : (H.reflection J hU hP hM hw hp ho).CompactProjection C.K)
    (hb : ν {u : J.I.D.N | D.g⁻¹ * (u : rationalPoints G) * D.g ∈ C.K} = H.base.mass)
    (same : ∀ v, J.left.value v = J.right.value v)
    (clear : J.I.ClearedValues (J.I.translate J.w) J.maximal)
    (reg : J.I.RegularMap (J.I.translate J.w) J.maximal) (x : ℂ)
    (initial : ∀ᶠ s in 𝓝 x,
      let α := X.maximalMultiplier ψ τ (inv D.g) s
      let β := X.refinedMultiplier ψ τ (inv D.g) s
      let z := (Y).P₀.χ (exponents X.b e s)
      α ≠ 0 → β ≠ 0 → z ∈ (Y).bottom.Ω ∧ H.base.num.val z / H.base.den.val z = β ∧
        ∃ I : StandardIntegral J.w (J.I.twisted s), I.OrbitMass C.K H.base.mass ∧
          ∀ f, (J.maximal s f).1.1 1 = α • (I.weyl f).1.1 1) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X J := by
  let R := H.reflection J hU hP hM hw hp ho
  letI := H.maximal_rightInvariant J hU ν
  have hm : H.base.mass = R.mass C.K ν := by
    have he : ν (R.test C.K) = H.base.mass := hb
    exact ENNReal.coe_injective (he.symm.trans (R.test_mass C.K ν C.compact))
  exact H.comparison J R ν ψ τ inv rfl rfl rfl rfl hw rfl same hc hm clear reg x initial

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
