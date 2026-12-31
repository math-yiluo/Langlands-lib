import Langlands.Endoscopy.Classification.AubertPrincipalGeometry
import Langlands.Endoscopy.Classification.AubertRowScale
import Langlands.Endoscopy.Classification.PacketMatching

/-! # Measured principal charts at the exchanged keys -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer Langlands.GroupScheme HarmonicAnalysis PrincipalCuts
open scoped PointInstances
universe u v w i g r o a b d

variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable E}
    {N : NormData α (Iso.refl T)}

namespace PrincipalCuts.Rational.MatchingData
open PacketTable.Orbital
variable (M : MatchingData N P S)

/-- Fix the terms and scalar for the factor in point normalization. -/
structure Whittaker where
  terms : Transfer.FactorTerms (N.Pairs E)
  scalar : ℂˣ
  normalized : ∀ z, N.twistRoot * (M.factors.Δ z : ℂ) = (scalar : ℂ) * (terms.prime z : ℂ)

variable {M} (R : M.Whittaker)

def Whittaker.datum : Datum F where
  X := { G := G, α := α, D := P, d := M.sourceConverges }
  H := T
  E := E
  S := S
  conv := M.targetConverges
  ordinary := M.ordinary
  trivial := M.trivial
  N := N
  A := M.factors
  measures := M.compatible
  reps := M.reps
  terms := R.terms
  scalar := R.scalar
  normalized := R.normalized

/-- Use the measured changes of variables for both sides of the principal embedding. -/
def Whittaker.chart {L Q : LocalGroup.{g}} {θ : MulAut L.X}
    (C : OrbitChart (Rational.group P.dg) L (rationalPoints.mapEquiv α) θ)
    (J : OrbitChart (Rational.group S.dg) (connected Q) 1 1) : Principal F L Q θ where
  m := R.datum
  point := C.e
  twist := C.twist
  sourceMeasure := ⟨C.e.continuous.measurable, C.haar⟩
  group := J.e
  targetMeasure := ⟨J.e.continuous.measurable, J.haar⟩

end PrincipalCuts.Rational.MatchingData

namespace PacketTable
open Orbital PrincipalCuts.Rational
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {L : PadicField.{b} p}
    {H : L.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H}
    {M : MatchingData N P S} (R : M.Whittaker)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)

namespace Orbital.Atlas

theorem uses_chart (A : Atlas F D)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (h : A.principal ⟨x,(D.gl x).principal⟩ = some (R.chart C J)) :
    A.table.UsesMatchingData x M C J := by
  intro f t
  change A.glRelation ⟨x,(D.gl x).principal⟩ f t ↔ _
  unfold glRelation
  rw [h]
  exact (M.matches_fixed _ _).symm

/-- Change only the principal entry specified by the key. -/
def setPrincipal (A : Atlas F D) (x : Key K)
    (U : Principal F (D.gl x).glGroup (B.group x) (D.gl x).twist) : Atlas F D :=
  { A with principal := Function.update A.principal ⟨x,(D.gl x).principal⟩ (some U) }

omit [CharZero F] in
theorem at_setPrincipal (A : Atlas F D) (x : Key K)
    (U : Principal F (D.gl x).glGroup (B.group x) (D.gl x).twist) :
    (A.setPrincipal x U).principal ⟨x,(D.gl x).principal⟩ = some U :=
  Function.update_self _ _ _

end Orbital.Atlas
namespace GLComparison.Coordinates
variable (Z : Y.Coordinates P)

def install (A : Atlas F D) : Atlas F D :=
  (A.setPrincipal s.original (R.chart Z.source (sourceConnected J s))).setPrincipal x
    (R.chart Z.target J)

omit [CharZero F] in
private theorem chart_eq {y : Key K} (h : y = x) (e : (B.P y).group = (B.P x).group)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (C' : OrbitChart (Rational.group P.dg) (D.gl y).glGroup (rationalPoints.mapEquiv α) (D.gl y).twist)
    (J' : OrbitChart (Rational.group S.dg) (connected (B.group y)) 1 1)
    (he : HEq C'.e C.e) (hj : ∀ z, J'.e z = connectedMap (B := B) e.symm (J.e z)) :
    HEq (R.chart C' J') (R.chart C J) := by
  subst y
  have hJ : J'.e = J.e := ContinuousMulEquiv.ext fun z => hj z
  cases C
  cases C'
  cases J
  cases J'
  cases eq_of_heq he
  cases hJ
  rfl

omit [CharZero F] in
private theorem at_other (A : Atlas F D) (x y : Key K)
    (U : Principal F (D.gl x).glGroup (B.group x) (D.gl x).twist)
    (V : Principal F (D.gl y).glGroup (B.group y) (D.gl y).twist)
    (same : y = x → HEq V U) :
    ((A.setPrincipal y V).setPrincipal x U).principal ⟨y,(D.gl y).principal⟩ = some V := by
  by_cases h : y = x
  · subst y
    cases eq_of_heq (same rfl)
    exact Atlas.at_setPrincipal _ _ _
  · have ne : (⟨y,(D.gl y).principal⟩ : PrincipalIndex D) ≠ ⟨x,(D.gl x).principal⟩ :=
      fun he => h (congrArg PrincipalIndex.key he)
    exact (Function.update_of_ne ne _ _).trans (Atlas.at_setPrincipal _ _ _)

/-- One datum gives both matching predicates. A coincident key requires agreement
of the two general linear coordinates there. -/
theorem installed (A : Atlas F D) (same : s.original = x → HEq Z.source.e Z.target.e) :
    let U := Z.install R J A
    U.table.UsesMatchingData x M Z.target J ∧
      U.table.UsesMatchingData s.original M Z.source (sourceConnected J s) := by
  refine ⟨Atlas.uses_chart R J _ _ (Atlas.at_setPrincipal _ _ _),
    Atlas.uses_chart R _ _ _ (at_other A _ _ _ _ ?_)⟩
  exact fun h => chart_eq R J h s.packetGroup_eq Z.target Z.source (sourceConnected J s)
    (same h) (fun _ => rfl)

theorem installed_row (A : Atlas F D) (same : s.original = x → HEq Z.source.e Z.target.e) :
    let U := Z.install R J A
    let M' := M.scaled (B.correctionUnit (B.P x).group)
    U.table.row.UsesMatchingData x M' Z.target J ∧
      U.table.row.UsesMatchingData s.original M' Z.source (sourceConnected J s) := by
  obtain ⟨h,h'⟩ := Z.installed R J A same
  have old := h'.row
  rw [s.packetGroup_eq] at old
  exact ⟨h.row,old⟩

end GLComparison.Coordinates

namespace GLComparison

/-- Retain the complex, representation and operator when installing principal charts. -/
def onAtlas (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H) (U : Atlas F D) :
    GLComparison U.table.row s H :=
  ⟨Y.X,Y.shape,Y.supported,Y.source,Y.target,Y.oldTwist,Y.newTwist,Y.input,Y.operator⟩

def SchemeModel.onAtlas (A : Y.SchemeModel α) (U : Atlas F D) : (Y.onAtlas U).SchemeModel α :=
  ⟨A.group,A.matrix,A.twist⟩

/-- Construct the measured principal comparison data from point coordinates.
Only the translated level geometry is required after the atlas is installed. -/
theorem geometry_onAtlas (A : Y.SchemeModel α) (m : OrbitalMeasures α A.dg)
    (haar : Y.transport.SameHaar) (factors : Factors N (A.source m) S)
    (compat : N.CompatibleMeasures (A.source m) S) (ord : Rational.Ordinary S)
    (ht : IsConnectedReductive T) (U : Atlas F D) :
    let M := MatchingData.ofFactors factors compat (A.source_trivial m) ord
    let C := A.coordinates m haar
    ∀ (R : M.Whittaker) (_ : s.original = x → HEq C.source.e C.target.e),
    let V := C.install R J U
    let Y' := Y.onAtlas V
    let M' := M.scaled (B.correctionUnit (B.P x).group)
    ∀ (Z : V.table.row.OrderedCuts x 0) (e : Z.rows.Relabel (V.table.row.packetRows x 0))
      (cut : ∀ t, TwistedAubert.reflect t = t → Y'.CutLevi t),
    (∀ q ∈ standard x.G, (Z.ordinaryChart e q).levi.ReductivePoints F) →
    (letI := Y'.ambientHaar.2
     letI := Z.connected_secondCountable e
     (Y'.sharedRowsOver F Z e cut (V.table.row.rationalRows x M' C.target J)).data.RationalRays
       (D := V.table.row) (Y := Y') M' C.target J) → Y'.PrincipalGeometry F Z e := by
  intro M C R same V Y' M' Z e cut hlevi rays
  obtain ⟨hx,hs⟩ := C.installed_row R J U same
  exact .ofFactors (A.onAtlas V) m haar J (M.scaledFactors (B.correctionUnit (B.P x).group))
    compat ord ht cut hlevi ⟨hx,hs,rays⟩

end GLComparison
end PacketTable
end Langlands.Endoscopy.Classification
