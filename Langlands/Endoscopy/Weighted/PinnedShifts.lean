import Langlands.Endoscopy.Weighted.PinnedDiagrams
import Langlands.Endoscopy.Weighted.MatchedSlices
import Langlands.Endoscopy.Weighted.IntervalCharts

/-! # The stable comparison from pinned diagrams and matched slices -/

noncomputable section
open Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField Langlands.LocalField
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Unramified
open OrbitalTranslation Langlands.GroupScheme.RelativeRoot

universe u v w t r e s m x y z d f g a₁ a₂ a₃
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I J : Type} [Fintype I] [Fintype J]
  {P : InducedRegular.{u,v,w,t,e,t} F} {H : InducedClasses.{u,v,w,t,e,t,s,t} P}
  [TopologicalSpace P.L.X] [TopologicalSpace P.L.X']
  [IsTopologicalGroup P.L.M'] [MeasurableSpace P.L.M'] [BorelSpace P.L.M']

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false

/-- The pinned Levi and target are used simultaneously for the class
comparison and the diagram coordinates of the regular transfer. -/
structure PinnedShifts (H : InducedClasses.{u,v,w,t,e,t,s,t} P) [TopologicalSpace H.K] [IsAlgClosed H.K]
    (I J : Type) [Fintype I] [Fintype J] where
  S : Finset (I → ℤ)
  S' : Finset (J → ℤ)
  D : J → I → ℤ
  restricted : RestrictedCharacters S S' D
  card : Fintype.card restricted.B ≤ P.dim
  dg : Measure P.M
  dh : Measure P.L.M'
  [haar : dg.IsHaarMeasure]
  [haar' : dh.IsHaarMeasure]
  Z : Torus F I →* P.M
  A : Rational P.A P.L.P dg P.L.ω P.L.p
  labels : A.LabelSpace H.p Z
  B : OrbitalTranslation.Stable.{u,v,u,u,d} P.B P.L.Q dh P.L.q
  L : GroupScheme (Spec (CommRingCat.of H.K))
  L' : GroupScheme (Spec (CommRingCat.of H.K))
  [affine : IsAffineHom L.X.hom]
  [affine' : IsAffineHom L'.X.hom]
  X : Type t
  Q : TwistedSpace (rationalPoints L') X
  embed : P.L.X' → X
  E : StableProjection Q embed H.C
  M : CentralMotion E P.L.Q (Torus F J)
  presentation : CentralMotion.Presentation E B H.q
  preserved : ∀ t, B.chart.Preserved P.L.Q (M.z t)
  transport : ∀ t i j, P.L.Q.left (M.z t) (P.L.q i) = P.L.q j → ∀ a b,
    P.L.Q.IsConjugate ⊤ (P.L.Q.left (M.z t) (B.rep i a)) (B.rep j b) →
      ∃ g, (B.orbit i a).Transport (B.orbit j b) (M.z t) g
  C : ShiftCoordinates H.K I
  C' : ShiftCoordinates H.K J
  U : PinningClasses L' Q
  j : C'.T.toGrp ⟶ U.pin.torus.toGrp
  θ : H.G ≅ H.G
  W : U.PinnedLevi L C.T θ
  folding : W.Folding
  levi : H.M = torusCentralizer (W.k ≫ W.p.inclusion ≫ W.i)
  restriction : ∀ χ, C.coord (characterLattice.comapHom W.k (W.lattice χ)) =
    pullChar D (C'.coord (characterLattice.comapHom j χ))
  geom : ∀ t, M.geom t = rationalPoints.map U.pin.inclusion (rationalPoints.map j (C'.point H.emb t))
  roots_mem : ∀ χ ∈ roots (W.k ≫ W.p.inclusion ≫ W.i), C.coord χ ∈ S
  semisimple : ∀ x : E.ss, U.Semisimple (embed x.val)
  cont : ∀ a : Γ(L'.X.left, ⊤), Continuous fun x =>
    (Scheme.ΓSpecIso (CommRingCat.of H.K)).hom.hom ((U.coord (embed x)).left.appTop.hom a)
  rep : ∀ c, ∃ x : E.ss, E.π x = c ∧ W.source.quotient.chart.Represents (embed x.val) (H.y c)
  atlas : DiagramAtlas.{t,u,v,d} P.L W.twist (Iso.refl L')
  restrict : ∀ i, (atlas.coord i).Restriction W C' j D
  source : ∀ r y, atlas.src (P.L.P.left (Z r) y) =
    rationalPoints.map (W.k ≫ W.p.inclusion) (C.point H.emb r) * atlas.src y
  target : ∀ x, atlas.tgt x = U.coord (embed x)
  rows : ∀ n, AuxiliaryRows (P.aux n) H.q P.L.ambient
  lift : ∀ n, AuxiliaryRows.ClassLift.{u,v,t,s,t} (rows n) M.σ
  matched : MatchedSlices H rows

namespace PinnedShifts
attribute [local instance] affine affine' haar haar'
variable [TopologicalSpace H.K] [IsAlgClosed H.K] (V : PinnedShifts.{u,v,w,t,e,s,d} H I J)

theorem compatible (r : Torus F I) : V.atlas.Compatible (V.Z r) (V.M.z (torusMap V.D r)) := by
  refine ⟨_, V.W.central_point (V.C.point H.emb r), V.M.geom (torusMap V.D r), ?_, V.source r, ?_⟩
  · intro i
    rw [V.geom]
    exact DiagramCoordinates.Restriction.matches V.W V.C' V.j V.D (V.atlas.coord i) (V.restrict i) H.emb r
  · intro x
    rw [V.target, V.target, V.M.extend]
    have h (g : rationalPoints V.L') (b : V.X) : V.U.coord (V.Q.left g b) = g * V.U.coord b := by
      nth_rw 1 [← V.U.left_coord b]
      rw [← V.Q.mul_left, V.U.coord_left]
    exact h _ _

/-- Use the folded class comparison, the same central map on all regular
charts, and the common Haar normalization of the matched slices. -/
def orbital [CharZero F] [T2Space H.K] : OrbitalShifts.{u,v,w,t,e,t,s,t,d} H I J where
  S := V.S
  S' := V.S'
  D := V.D
  restricted := V.restricted
  card := V.card
  dg := V.dg
  dh := V.dh
  haar := V.haar
  haar' := V.haar'
  Z := V.Z
  A := V.A
  labels := V.labels
  B := V.B
  G := rationalPoints V.L'
  X := V.X
  Q := V.Q
  «ι» := V.embed
  E := V.E
  M := V.M
  presentation := V.presentation
  preserved := V.preserved
  transport := V.transport
  source := V.L
  target := V.L'
  θ := V.W.twist
  θ' := Iso.refl _
  atlas := V.atlas
  compatible := V.compatible
  inner := fun r => H.G.innerIso
    (rationalPoints.map (V.W.k ≫ V.W.p.inclusion ≫ V.W.i) (V.C.point H.emb r))
  geometricAction := by
    rw [V.levi]
    exact V.W.geometricAction V.E V.folding H.emb V.M V.semisimple V.cont V.C' V.j V.D
      V.restriction V.geom V.S V.roots_mem H.y V.rep
  rows := V.rows
  lift := V.lift
  slices := V.matched.slices

attribute [local instance] AuxiliaryRows.ClassLift.group AuxiliaryRows.ClassLift.top
  AuxiliaryRows.ClassLift.tg AuxiliaryRows.ClassLift.meas AuxiliaryRows.ClassLift.borel
  AuxiliaryRows.ClassLift.topX AuxiliaryRows.ClassLift.grp

/-- The stable identity from the regular family and the ordinary interval calculations. -/
theorem compare [CharZero F] (hp : 5 < residueChar F)
    (sep : LeviSeparationStatement.{e,t}) (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {Index : Type r} (p : Index → InducedRegular.{u,v,w,t,e,t} F)
    (hreg : RegularSupportIdentity (fun i => (p i).L.rows.regular)
      (fun i j => ((p i).sums j).endoscopic) (fun i j => ((p i).sums j).transferred))
    (i : Index) {H : InducedClasses.{u,v,w,t,e,t,s,t} (p i)} [TopologicalSpace H.K]
    [IsAlgClosed H.K] [T2Space H.K]
    [TopologicalSpace (p i).L.X] [TopologicalSpace (p i).L.X']
    [IsTopologicalGroup (p i).L.M'] [MeasurableSpace (p i).L.M'] [BorelSpace (p i).L.M']
    [SecondCountableTopology (p i).L.M'] [LocallyCompactSpace (p i).L.M']
    (V : PinnedShifts.{u,v,w,t,e,s,d} H I J)
    (T : IntervalChart.{u,v,t,e,t,s,m,x,y,z,f,g,a₁,a₂,a₃}
      (p i).R H.ordinary (p i).dim V.S V.A.chart (p i).L.P V.Z V.labels.action)
    (U : ∀ n, IntervalChart.{u,v,t,e,t,s,m,x,y,z,f,g,a₁,a₂,a₃}
      ((p i).aux n).ordinary (V.rows n).O (p i).dim V.S'
      (V.lift n).A.chart (V.lift n).P (V.lift n).M.z (V.lift n).M.σ) :
    ∀ δ, H.stable.OnFiniteOrbits δ → H.ordinary.OnFiniteOrbits ((p i).L.T.dualMap δ) ∧
      (distributionTower (p i).tower (p i).aux).rE (p i).root (p i).D.coefficient δ =
        (p i).R.r ((p i).L.T.dualMap δ) :=
  OrbitalShifts.compare_intervals hp sep twist p hreg i V.orbital T U

end PinnedShifts
end Langlands.Endoscopy.Weighted.Unramified
