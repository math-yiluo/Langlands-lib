import Langlands.Endoscopy.Weighted.DiagramFixedLattice
import Langlands.Endoscopy.Weighted.PinnedDiagramComparison

/-! # The coroot of a restricted root in the pinned centralizer -/


noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard RealTorusSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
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

namespace Barred
variable {V} {t : V.secondPin.rootDatum.Base} (R : V.Barred t)
  (E : DiagramOriginalPinning T) (s : (firstPin Q).rootDatum.Base)

local notation "C₀" => E.refCoords Q s
local notation "M₀" => sourcePinned Q s

/-- The original based action, the geometric quotient and the inclusion
of the torus of the barred group through the inner twist. -/
def fixedLattice : DiagramFixedLattice E.datum (M₀).datum R.group.datum :=
  let c := Classical.choice (diagramUnramifiedCoordinates Q (C₀))
  { θ := E.θ
    based := E.based
    n := c.n
    π := (C₀).projection
    quotient := c.quotient
    g := R.inclusion s (C₀)
    inj := c.injective.comp R.comparison.e.coweightEquiv.injective
    fixed := fun x => by
      unfold inclusion
      rw [LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr R.comparison.e.coweightEquiv.surjective)]
      exact c.image x }

private def torusMap : (𝕋).obj Q.torus.W ⟶ E.pin.torus :=
  Additive.ofMul ((𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom) ≫ E.chart.hom

private theorem torusSquare (V : DiagramOriginalDirection Q P) :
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

private theorem cocharacter (y : R.group.datum.Y) :
    (R.fixedLattice E s).g y = cocharacterMapInt (torusMap (Q := Q) E)
      (R.comparison.e.coweightEquiv y) := by
  refine (E.coord_chart _).trans ?_
  change E.coord (E.coord.symm (diagramPush
    ((𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom)
    (R.comparison.e.coweightEquiv y))) ≫ E.chart.hom = _
  rw [LinearEquiv.apply_symm_apply]
  exact Category.assoc _ _ _

/-- Lift centralizer reflections through the normalizer of the pinned torus
before constructing either simply connected endoscopic cover. -/
def fixedReflections : (R.fixedLattice E s).Reflections := by
  let f := torusMap (Q := Q) E
  have hc : torusCentralizer (CommGroupScheme.groupHom f ≫ E.pin.inclusion) =
      SubgroupFunctor.range E.pin.inclusion := by
    obtain ⟨y, hy⟩ := (R.fixedLattice E s).regular
    apply DiagramReflectionLift.centralizer E.pin f (R.comparison.e.coweightEquiv y)
    intro χ hχ
    obtain ⟨k, rfl⟩ : ∃ k, E.pin.rootDatum.root k = χ := by
      rw [← Set.mem_range, E.pin.isRootDatum.2.1]
      exact hχ
    have h := hy k
    rw [R.cocharacter] at h
    rw [← E.pin.isRootDatum.1]
    exact h
  let i := Classical.choose (torusSquare E V)
  choose w _ hw using DiagramReflectionLift.exists_weyl V.secondPin.toSplitPinning E.pin i f
    (Classical.choose_spec (torusSquare E V)) hc
  refine ⟨fun j => w (R.comparison.e.indexEquiv.symm j), fun j y => ?_⟩
  rw [R.cocharacter, R.cocharacter]
  erw [R.comparison.e.coweightEquiv_coreflection]
  exact hw _ _

/-- Recover the full coroot scale from the two root evaluations and the
first coroot. The input root in the ambient datum is indivisible on restriction. -/
theorem folded (i : (M₀).datum.I) (a : E.datum.I) (j : R.group.datum.I) (d : DiagramRootCase)
    (ha : ¬ ∃ β, ∀ y, E.datum.datum.root' a (R.inclusion s (C₀) y) =
      2 * E.datum.datum.root' β (R.inclusion s (C₀) y))
    (hr : ∀ x, (M₀).datum.datum.root' i ((C₀).projection x) =
      (d.secondRootFactor * d.normFactor) • diagramRootSum (D := E.datum) E.θ
        (Function.minimalPeriod E.θ.indexEquiv a) a x)
    (hc : (M₀).datum.datum.coroot i = d.firstCorootFactor •
      (C₀).projection (E.datum.datum.coroot a))
    (hb : ∀ y, R.group.datum.datum.root' j y = d.secondRootFactor •
      E.datum.datum.root' a (R.inclusion s (C₀) y)) :
    R.inclusion s (C₀) (R.group.datum.datum.coroot j) =
      (d.firstCorootFactor * d.normFactor) • diagramNorm (D := E.datum) E.θ
        (Function.minimalPeriod E.θ.indexEquiv a) (E.datum.datum.coroot a) := by
  refine (R.fixedReflections E s).coroot a j d.secondRootFactor
    (d.firstCorootFactor * d.normFactor) (by cases d <;> decide) ha hb ?_
  have h : (M₀).datum.datum.root' i ((M₀).datum.datum.coroot i) = 2 :=
    (M₀).datum.datum.pairing_same i
  rw [hc, map_nsmul, hr, ← mul_smul, mul_left_comm] at h
  exact h

end Barred
end DiagramOriginalDirection
end Langlands.Endoscopy.Weighted
