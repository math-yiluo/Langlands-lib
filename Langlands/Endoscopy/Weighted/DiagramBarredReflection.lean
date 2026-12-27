import Langlands.Endoscopy.Weighted.DiagramGeometricReflection
import Langlands.Endoscopy.Weighted.DiagramBarredPinning
import Langlands.Endoscopy.Weighted.DiagramOriginalBorel
import Langlands.Endoscopy.Weighted.DiagramPinnedDirection
import Langlands.GroupScheme.Rational.TorusSplitPartTransfer

/-! # The reflection lift in the original pinned group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard RealTorusSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace DiagramReflectionLift

universe u

/-- A torus map carrying one cocharacter to a generic one has the same
centralizer as the maximal torus. -/
theorem centralizer {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) {S : CommGroupScheme (Spec (CommRingCat.of K))}
    (f : S ⟶ p.torus) (y : cocharacterLattice S)
    (hy : IsGenericCocharacter p.inclusion (cocharacterMapInt f y)) :
    torusCentralizer (CommGroupScheme.groupHom f ≫ p.inclusion) =
      SubgroupFunctor.range p.inclusion := by
  rw [← maximalTorusCentralizer K G p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus]
  apply le_antisymm
  · rw [← genericCentralizer K G p.isConnectedReductive p.torus p.inclusion
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) _ hy,
      ← torusCentralizer_gm_eq_dynamicCentralizer]
    apply torusCentralizer_le_of_factor _ _ (CommGroupScheme.groupHom y)
    exact (Category.assoc _ _ _).symm
  · exact torusCentralizer_le_of_factor _ _ _ rfl

end DiagramReflectionLift

attribute [local instance] twistedLeviTopology

universe v w z

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {iM : D.G ⟶ G} {T : TwistedLeviModel A U iM}
  {H : Type z} [Group H] [TopologicalSpace H] {r : rationalPoints G →* H} {j : Y → H}
  {Q : DiagramUnramified O ε} {P : CentralizerPoint T r j}

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient

variable (V : DiagramOriginalDirection Q P)

private theorem ambient_square {R S : BasedDatum.{0,0,0}} {C : DiagramReferenceCoordinates D R S}
    (E : DiagramOriginalBorel T C) :
    ∃ i : (𝔹).obj P.D ⟶ (𝔹).obj G,
      (𝔹).map (Q.torus.a ≫ V.i) ≫ i =
        ((𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom) ≫
          CommGroupScheme.groupHom E.chart.hom ≫ E.pin.inclusion := by
  let g := GeometricLie.sectionOver Ω
    (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) (CommAlgCat.of F Ω) Q.pair.g₀)
  have h := Q.pair.conjG
  unfold GeometricLie.ConjugatesTori at h
  refine ⟨(𝔹).map P.incl ≫ (((𝔹).obj G).innerIso (g ≫ ((𝔹).map iM).hom.hom)).hom, ?_⟩
  rw [E.torus, Category.assoc, ← Category.assoc (CommGroupScheme.groupHom Q.pair.c.hom),
    h, Category.assoc, GroupScheme.innerIso_hom_comp, ← Category.assoc, ← Functor.map_comp,
    ← Category.assoc, ← Functor.map_comp, Category.assoc, V.square, ← Category.assoc,
    Q.torus.square, Category.assoc]
  simp only [Functor.map_comp, Category.assoc, g]

variable {V} {t : V.secondPin.rootDatum.Base} (R : V.Barred t)
  (s : (firstPin Q).rootDatum.Base) {a m b : DiagramPinned F (SeparableClosure F)}

/-- The barred pinning and the cocharacter chart on the original torus
lift the reflections in the connected centralizer. -/
def Barred.reflections (L : DiagramLieData (sourcePinned Q s) a m b R.group)
    (C : DiagramReferenceCoordinates D L.D (sourcePinned Q s).datum)
    (ht : ∀ u : R.group.datum.Y, C.fixed Q (R.comparison.e.coweightEquiv u) = L.C.g u)
    (E : DiagramOriginalBorel T C)
    (ep : RootPairing.Equiv E.pin.rootDatum L.D.datum)
    (he : ∀ y, ep.coweightEquiv y = C.source y ≫ E.chart.hom)
    (hb : L.T.θ.indexEquiv '' L.D.simple = L.D.simple) :
    DiagramReflectionLift L.C := by
  let f : (𝕋).obj Q.torus.W ⟶ E.pin.torus :=
    Additive.ofMul ((𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom) ≫ E.chart.hom
  have hg (y : R.group.datum.Y) :
      ep.coweightEquiv (L.C.g y) = cocharacterMapInt f (R.comparison.e.coweightEquiv y) := by
    rw [he, ← ht]
    change C.source (C.source.symm _) ≫ E.chart.hom = _
    rw [LinearEquiv.apply_symm_apply]
    exact Category.assoc _ _ _
  have hc : torusCentralizer (CommGroupScheme.groupHom f ≫ E.pin.inclusion) =
      SubgroupFunctor.range E.pin.inclusion := by
    obtain ⟨y, hy⟩ := L.C.regular_fixed hb
    apply DiagramReflectionLift.centralizer E.pin f (R.comparison.e.coweightEquiv y)
    intro χ hχ
    obtain ⟨k, rfl⟩ : ∃ k, E.pin.rootDatum.root k = χ := by
      rw [← Set.mem_range, E.pin.isRootDatum.2.1]
      exact hχ
    obtain ⟨i, rfl⟩ := E.index.surjective k
    rw [← hg, he, ← E.roots]
    exact hy i
  let i := Classical.choose (V.ambient_square E)
  exact DiagramReflectionLift.ofGeometry L.C V.secondPin.toSplitPinning E.pin i f
    (Classical.choose_spec (V.ambient_square E)) hc R.comparison.e ep hg

end DiagramOriginalDirection

end Langlands.Endoscopy.Weighted
