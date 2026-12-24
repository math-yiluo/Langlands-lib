import Langlands.Endoscopy.Weighted.DiagramOriginalBorel
import Langlands.Endoscopy.Weighted.DiagramStarComparison
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.GroupScheme.Rational.TorusCentralizerMaximalSplit
import Langlands.GroupScheme.Dynamic.RepresentedStructure

/-! # Pinnings on the two centralizer tori of a diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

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
local notation "β" => algebraBaseMap F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramOriginalDirection

variable (V : DiagramOriginalDirection Q P)

/-- The maximal torus of the connected Levi centralizer is also
maximal in the ambient connected centralizer. -/
theorem maximal : IsMaximalTorus (Q.torus.a ≫ V.i) := by
  let c := CommGroupScheme.groupHom V.x ≫ Q.torus.a ≫ V.i
  apply Q.torus.maximal.comp_torusCentralizer Q.point.red c V.i
  · rw [torusCentralizer_gm_eq_dynamicCentralizer]
    exact V.original
  · exact Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer c V.original

local instance affineEndo : IsAffineHom Q.pair.E.X.hom := Q.pair.redE.isAffineHom

local instance finiteEndo : LocallyOfFiniteType Q.pair.E.X.hom := by
  let := Q.pair.redE.smooth
  infer_instance

local instance finiteAmbient : LocallyOfFiniteType P.D.X.hom := by
  have : Smooth P.D.X.hom := by unfold CentralizerPoint.D; infer_instance
  infer_instance

/-- An initial geometric pinning on the endoscopic centralizer torus. -/
def firstPin (Q : DiagramUnramified O ε) : GaloisPinningData F Ω Q.pair.E :=
  GaloisPinningData.ofSplittingField Q.pair.redE Q.pair.B Q.pair.b Q.pair.splitB.1 Ω
    (GaloisPinningData.isSplitTorus_separableClosure _ Q.pair.splitB.1.1)

/-- An initial geometric pinning on the neutral fixed torus. -/
def secondPin : GaloisPinningData F Ω P.D :=
  GaloisPinningData.ofSplittingField
    ((V.model.reductive.isConnectedReductive_algebraMap F).of_iso V.model.model.genericIso.symm)
    Q.torus.W (Q.torus.a ≫ V.i) V.maximal Ω
    (GaloisPinningData.isSplitTorus_separableClosure _ Q.torus.maximal.1)

/-- Select the prescribed base on the same torus and choose its root vectors. -/
def rebase (p : GaloisPinningData F Ω G) (s : p.rootDatum.Base) :
    GaloisPinningData F Ω G :=
  { p with
    base := s
    pinning := RootPinning.ofSplitMaximalTorus p.isConnectedReductive p.isSplitTorus
      _ p.isMaximalTorus p.rootDatum p.isRootDatum s }

variable {m a h b g : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData m a h b g} {C : DiagramReferenceCoordinates D L.D m.datum}

/-- Endoscopic pinning with the base transported from `m`. -/
def leftPin (e : RootPairing.Equiv m.pin.rootDatum (firstPin Q).rootDatum) :
    GaloisPinningData F Ω Q.pair.E :=
  rebase (firstPin Q) (m.pin.base.map e)

/-- Pinning of the connected centralizer with the base transported back from `g`. -/
def rightPin (e : RootPairing.Equiv V.secondPin.rootDatum g.pin.rootDatum) :
    GaloisPinningData F Ω P.D :=
  rebase V.secondPin (g.pin.base.map (RootPairing.Equiv.symm _ _ e))

/-- Root data on the actual diagram tori. The two cocharacter maps
realize the stipulated endoscopic and fixed-lattice coordinates. -/
structure CentralizerData (V : DiagramOriginalDirection Q P)
    (L : DiagramLieData m a h b g) (C : DiagramReferenceCoordinates D L.D m.datum) where
  left : RootPairing.Equiv m.pin.rootDatum (firstPin Q).rootDatum
  right : RootPairing.Equiv V.secondPin.rootDatum g.pin.rootDatum
  first : ∀ u : m.datum.Y, C.endoscopic Q (left.coweightEquiv.symm u) = u
  second : ∀ u : g.datum.Y, C.fixed Q (right.coweightEquiv u) = L.C.g u
  starLeft : ∀ σ : Ω ≃ₐ[F] Ω, left.comp (m.pin.starAction σ).val =
    ((leftPin (Q := Q) (m := m) left).starAction σ).val.comp left
  starRight : ∀ σ : Ω ≃ₐ[F] Ω, right.comp ((V.rightPin (g := g) right).starAction σ).val =
    (g.pin.starAction σ).val.comp right

namespace CentralizerData

variable {V} (R : CentralizerData V L C)

/-- The source comparison, including preservation of the chosen base. -/
def source : DiagramStarComparison m.pin (leftPin (Q := Q) (m := m) R.left) where
  e := R.left
  star := R.starLeft
  based := by
    classical
    intro i
    change i ∈ m.pin.base.support ↔ R.left.indexEquiv i ∈ (m.pin.base.map R.left).support
    rw [RootPairing.Base.support_map_eq, Finset.mem_image]
    constructor
    · exact fun hi => ⟨i, hi, rfl⟩
    · rintro ⟨k, hk, he⟩
      rwa [← R.left.indexEquiv.injective he]

/-- The ambient comparison in the direction of the barred group. -/
def target : DiagramStarComparison (V.rightPin (g := g) R.right) g.pin where
  e := R.right
  star := R.starRight
  based := by
    classical
    intro i
    change i ∈ (g.pin.base.map (RootPairing.Equiv.symm _ _ R.right)).support ↔
      R.right.indexEquiv i ∈ g.pin.base.support
    rw [RootPairing.Base.support_map_eq, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      change R.right.indexEquiv (R.right.indexEquiv.symm k) ∈ g.pin.base.support
      rwa [Equiv.apply_symm_apply]
    · exact fun hi => ⟨_, hi, R.right.indexEquiv.symm_apply_apply i⟩

/-- The two torus charts are induced by the pinned isomorphisms. -/
def charts : DiagramUnramifiedCharts Q L C where
  first := R.source.pinned.torusIso
  second := R.target.pinned.torusIso.symm
  first_eq := by
    intro u
    rw [R.source.cocharacter]
    exact R.first u
  second_eq := by
    intro u
    have e := R.target.cocharacter (R.target.e.coweightEquiv u)
    rw [LinearEquiv.symm_apply_apply] at e
    refine Eq.trans (congrArg (C.fixed Q) ?_) (R.second u)
    change u ≫ R.target.pinned.torusIso.inv = R.target.e.coweightEquiv u
    rw [← e, Category.assoc, Iso.hom_inv_id, Category.comp_id, e]

/-- Restrict the geometric comparisons at the original direction. -/
def restriction (E : DiagramOriginalBorel T C) : DiagramAmbientRestriction Q L C := by
  refine V.restriction E R.charts R.source.pinned.groupIso R.source.innerComparison
    R.source.pinned.square R.target.pinned.groupIso R.target.innerComparison ?_
  let d := R.target.pinned.torusIso
  have hs : (𝔹).map (Q.torus.a ≫ V.i) ≫ R.target.pinned.groupIso.hom =
      CommGroupScheme.groupHom d.hom ≫ g.pin.toSplitPinning.inclusion :=
    R.target.pinned.square
  rw [Functor.map_comp, Category.assoc] at hs
  change (CommGroupScheme.groupHom d.inv ≫ (𝔹).map Q.torus.a) ≫ _ = _
  rw [Category.assoc, hs, ← Category.assoc]
  change CommGroupScheme.groupHom (d.inv ≫ d.hom) ≫ _ = _
  rw [d.inv_hom_id]
  exact Category.id_comp _

end CentralizerData

end DiagramOriginalDirection
end Langlands.Endoscopy.Weighted
