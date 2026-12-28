import Langlands.Endoscopy.CoTempered.StarProductJacquet
import Langlands.Endoscopy.CoTempered.StarSegmentInduction
import Langlands.Representation.Aubert.General.ParabolicSupportGradeSurvivor
import Langlands.Representation.Aubert.General.RationalLeviRegularity
import Langlands.Representation.Filtration.SingleSurvivingGrade
import Langlands.Representation.Induction.SmoothModuleTransport

/-! # Product form of a surviving orbit for two parabolics -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient HaarModulus ClosedSemidirect
open scoped NNReal
universe t v k i g r o u

namespace TableLevi
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {G H R M : B.C.G} {n m l : ℕ}

/-- Filter the Jacquet module at `P` of induction from `L` by double coset support. -/
def segmentSeries {B : PacketTable.{t,v,k,i,g,max g r,o} K} {G H R : B.C.G}
    (L : TableLevi B E G H n) (P : TableLevi B E G R m)
    {a : ℕ} (s : Geometric.OrderedDoubleCosets L.P P.P a)
    (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (b : B.S.Irr H) :
    ObjectRepFiltration (jacquet P (L.induced S b)).obj a :=
  letI := LocalGroup.isNonarchimedean (B.Y.group G)
  (jacquetSupportFiltration.{g,max g r} L.decomp L.closed P.decomp P.closed s).atObject
    ((L.tensorLeft S).obj ((B.Y.group H).model b))

/-- Source and target intersections of an orbit whose target parabolic
has full outside GL factor and residual parabolic `N.P`. -/
structure SegmentOrbit (L : TableLevi B E G H n) (P : TableLevi B E G R m)
    (N : TableLevi B E R M l) (w : (B.Y.group G).X) where
  I : Subgroup P.M
  A : Subgroup P.M
  U : Subgroup P.M
  d : IsSemidirectDecomposition I A U
  closed : IsClosed (U : Set P.M)
  compact : CompactSpace (Induction.LeftQuotient I)
  C : Subgroup L.M
  D : Subgroup L.M
  sourceClosed : IsClosed (D : Set L.M)
  norm : C ≤ Subgroup.normalizer (D : Set L.M)
  limit : Jacquet.Localization.IsLimitOfCompactSubgroups D
  intersection : ∀ x : P.M, x ∈ I ↔ w⁻¹ * (x : (B.Y.group G).X) * w ∈ L.P
  projects : ∀ x : P.P, w⁻¹ * (x : (B.Y.group G).X) * w ∈ L.P →
    w⁻¹ * ((P.decomp.projection x : P.M) : (B.Y.group G).X) * w ∈ L.P
  toRadical : ∀ x : L.M, x ∈ D → w * (x : (B.Y.group G).X) * w⁻¹ ∈ P.U
  fromRadical : ∀ x : L.P, w * (x : (B.Y.group G).X) * w⁻¹ ∈ P.U → L.decomp.projection x ∈ D
  inverseRadical : ∀ x : P.M, x ∈ U → w⁻¹ * (x : (B.Y.group G).X) * w ∈ L.U
  c : A ≃ₜ* C
  conjugates : ∀ x : A, ((c x : L.M) : (B.Y.group G).X) =
    w⁻¹ * ((x : P.M) : (B.Y.group G).X) * w
  product : ∀ x : P.M, x ∈ I ↔ P.equiv x ∈ N.segmentParabolic m
  e : U ≃ₜ* N.U
  radical : ∀ x : U, P.equiv x.val = (1,(e x).val)
  modulus : ∀ [LocallyCompactSpace L.M] [LocallyCompactSpace P.M]
      (hL : IsClosed (L.P : Set (B.Y.group G).X)) (x : I),
    (closedRestrictCharacter P.U P.closed P.M P.decomp.levi_le_normalizer (x : P.M) : ℝ≥0) *
        closedRestrictCharacter L.U L.closed L.M L.decomp.levi_le_normalizer (c (d.projection x) : L.M) *
        closedRestrictCharacter D sourceClosed C norm (c (d.projection x)) =
      (closedNormalizerCharacter (P.U ⊓ L.P.map (MulAut.conj w).toMonoidHom)
          (P.closed.inter (isClosed_conjMap w hL))
          ⟨((x : P.M) : (B.Y.group G).X), survivor_mem_normalizer P.decomp w intersection x.val x.2⟩ :
            ℝ≥0) ^ 2 * closedRestrictCharacter U closed I d.le_normalizer x

end TableLevi

/-- The support grade is residual induction once the source Jacquet action
is identified on the intersection, before the inducing half character. -/
def StarSegmentOrbitStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {G H R M : B.C.G} [SigmaCompactSpace (B.Y.group G).X] {n m l : ℕ}
    [IsTopologicalGroup (GeneralLinear m E)] (L : TableLevi B E G H n)
    (P : TableLevi B E G R m) (N : TableLevi B E R M l)
    {a : ℕ} (s : Geometric.OrderedDoubleCosets L.P P.P a)
    (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (b : B.S.Irr H) (j : Fin a)
    (T : L.SegmentOrbit P N (s.representative j)) (W : Rep.{max g r} ℂ (N.segmentParabolic m))
    (ht : L.InductionTopology), P.InductionTopology →
    Jacquet.Localization.IsLimitOfCompactSubgroups L.U →
    Jacquet.Localization.IsLimitOfCompactSubgroups P.U →
    letI := LocalGroup.isNonarchimedean (B.Y.group G)
    letI := (L.decomp.isClosed_levi_of_continuous_projection ht.1 ht.2.1).locallyCompactSpace
    let J := (normalizedJacquetFunctor T.D T.C T.sourceClosed T.norm).obj
      ((L.tensorLeft S).obj ((B.Y.group H).model b))
    let k := transportSubgroupEquiv P.equiv T.product
    Nonempty (Representation.Equiv (J.representation.comp (T.c.toMonoidHom.comp T.d.projection))
      (W.ρ.comp k.toMonoidHom)) →
    Nonempty (Representation.Equiv ((Induction.smoothInduced (N.segmentParabolic m)
      (twist (N.segmentCharacter m).toMonoidHom W.ρ)).comp P.equiv.toMonoidHom)
        ((L.segmentSeries P s S b).gradedRepresentation j).ρ)

end Langlands.Endoscopy.CoTempered
