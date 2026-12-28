import Langlands.Endoscopy.CoTempered.StarSegmentOrbit

/-! # Endpoint orbits of the segment support filtration -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient ClosedSemidirect MixedProductTensor
universe t v k i g r o u

namespace TableLevi
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {G H R : B.C.G} {n m l : ℕ}

/-- Outside coordinate and residual Levi projection on the product parabolic. -/
def segmentPair (N : TableLevi B E R H l) (m : ℕ) :
    N.segmentParabolic m →* GeneralLinear m E × N.M :=
  ((MonoidHom.fst _ _).comp (N.segmentParabolic m).subtype).prod
    (N.decomp.projection.comp (N.segmentInside m))

/-- The source radical is in the linear factor. `coord` reads the extracted
and remaining linear actions, allowing a reflection in the first one.
The residual action may also be transported, via `a`. -/
structure SegmentEnd (L : TableLevi B E G H n) (P : TableLevi B E G R m)
    (N : TableLevi B E R H l) (w : (B.Y.group G).X) where
  orbit : L.SegmentOrbit P N w
  U : Subgroup (GeneralLinear n E)
  M : Subgroup (GeneralLinear n E)
  closed : IsClosed (U : Set (GeneralLinear n E))
  norm : M ≤ Subgroup.normalizer (U : Set (GeneralLinear n E))
  coord : M →* GeneralLinear m E × GeneralLinear l E
  a : (B.Y.group H).X →* (B.Y.group H).X
  e : orbit.D ≃ₜ* U
  radical : ∀ x : orbit.D, L.equiv x.val = ((e x).val,1)
  f : orbit.C →* M
  linear : ∀ x : orbit.C, (L.equiv x.val).1 = (f x).val
  acts : ∀ x : orbit.I,
    let z := N.segmentPair m (transportSubgroupEquiv P.equiv orbit.product x)
    let y := orbit.c (orbit.d.projection x)
    coord (f y) = (z.1,(N.equiv z.2).1) ∧ a (L.equiv y.val).2 = (N.equiv z.2).2

end TableLevi

/-- A two-block normalized Jacquet calculation for the linear segment and
transport of the residual label identify the endpoint support grade. -/
def StarSegmentEndStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (F : LocalFieldData E),
    letI := F.topology
    letI := F.valuativeRel
    letI := F.localField
    ∀ {G H R : B.C.G} [SigmaCompactSpace (B.Y.group G).X] {n m l : ℕ}
      (L : TableLevi B E G H n) (P : TableLevi B E G R m) (N : TableLevi B E R H l)
      {d : ℕ} (s : Geometric.OrderedDoubleCosets L.P P.P d)
      (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E)) (b b' : B.S.Irr H) (j : Fin d)
      (T : L.SegmentEnd P N (s.representative j))
      (Z : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear m E))
      (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear l E)),
      L.InductionTopology → P.InductionTopology → N.InductionTopology →
      Jacquet.Localization.IsLimitOfCompactSubgroups L.U →
      Jacquet.Localization.IsLimitOfCompactSubgroups P.U →
      Nonempty (Representation.Equiv ((B.Y.group H).model b).representation
        (((B.Y.group H).model b').representation.comp T.a)) →
      letI := LocalFieldTopology.generalLinear_nonarchimedean E n
      letI := LocalFieldTopology.generalLinear_locallyCompactSpace E n
      Nonempty (((normalizedJacquetFunctor T.U T.M T.closed T.norm).obj S).representation.Equiv
        ((external Z.representation Y.representation).comp T.coord)) →
      Nonempty (((TableLevi.segmentSeries.{t,v,k,i,g,max u r,o,u} L P s S b).gradedRepresentation j).ρ.Equiv
        (tensor P Z (TableLevi.induced.{t,v,k,i,g,max u r,o,u} N Y b')))

end Langlands.Endoscopy.CoTempered
