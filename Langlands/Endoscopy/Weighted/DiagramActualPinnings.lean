import Langlands.Endoscopy.Weighted.DiagramCentralizerPinnings
import Langlands.Endoscopy.Weighted.DiagramUnramifiedCoordinatesProof

/-! # Coordinates on the actual diagram centralizers -/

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
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramOriginalDirection
open Nonstandard DiagramUnramifiedCoordinatesProof
attribute [local instance] affineEndo finiteEndo finiteAmbient

/-- Endoscopic centralizer with the indicated base on the diagram torus. -/
def sourcePinned (Q : DiagramUnramified O ε) (s : (firstPin Q).rootDatum.Base) :
    DiagramPinned F Ω where
  group := Q.pair.E
  pin := rebase (firstPin Q) s

variable (V : DiagramOriginalDirection Q P)

/-- Original connected centralizer with the indicated base on the fixed torus. -/
def targetPinned (s : V.secondPin.rootDatum.Base) : DiagramPinned F Ω where
  group := P.D
  pin := rebase V.secondPin s

variable (Q) (s : (firstPin Q).rootDatum.Base)

/-- The endoscopic coordinate is the cocharacter map induced by the
conjugation already specified in the diagram. -/
def actualReference {R : BasedDatum.{0,0,0}} (c : R.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj D.T))
    (θ : R.datum.Aut) (h : ∀ x, c (diagramTwist (D := R) θ x) =
      diagramPush ((𝔹).map D.α.asIso.hom) (c x)) :
    DiagramReferenceCoordinates D R (sourcePinned Q s).datum where
  source := c
  target := LinearEquiv.ofBijective _ (push_bijective Q.pair.d)
  θ := θ
  action := h

theorem actualReference_endoscopic {R : BasedDatum.{0,0,0}}
    (c : R.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj D.T))
    (θ : R.datum.Aut) (h : ∀ x, c (diagramTwist (D := R) θ x) =
      diagramPush ((𝔹).map D.α.asIso.hom) (c x))
    (u : (sourcePinned Q s).datum.Y) :
    (actualReference Q s c θ h).endoscopic Q u = u :=
  (actualReference Q s c θ h).target.symm_apply_apply u

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem base_map_id {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (p : GaloisPinningData F Ω M) (t : p.rootDatum.Base) :
    t.map (1 : p.rootDatum.Aut) = t := by
  classical
  have inj : Function.Injective (fun b : p.rootDatum.Base => b.support) := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    rw [RootPairing.Base.mk.injEq]
    exact h
  apply inj
  change Finset.image id t.support = t.support
  exact Finset.image_id

variable {Q} {a b m : DiagramPinned F (SeparableClosure F)} (t : V.secondPin.rootDatum.Base)

/-- With the centralizers themselves as the outer groups of the Lie diagram,
the only cocharacter comparison left to check is the inclusion on the fixed side. -/
def actualCentralizers
    (L : DiagramLieData (sourcePinned Q s) a m b (V.targetPinned t))
    (C : DiagramReferenceCoordinates D L.D (sourcePinned Q s).datum)
    (hs : ∀ u : (sourcePinned Q s).datum.Y, C.endoscopic Q u = u)
    (ht : ∀ u : (V.targetPinned t).datum.Y, C.fixed Q u = L.C.g u) :
    V.CentralizerData L C where
  left := (1 : (firstPin Q).rootDatum.Aut)
  right := (1 : V.secondPin.rootDatum.Aut)
  first := by
    intro u
    exact (hs _).trans ((1 : (firstPin Q).rootDatum.Aut).coweightEquiv.symm_apply_apply u)
  second := ht
  starLeft := by
    intro σ
    unfold leftPin
    change _ = ((rebase (firstPin Q) (s.map (1 : (firstPin Q).rootDatum.Aut))).starAction σ).val.comp _
    rw [base_map_id]
    exact (one_mul ((rebase (firstPin Q) s).starAction σ).val).trans (mul_one _).symm
  starRight := by
    intro σ
    unfold rightPin
    change RootPairing.Equiv.comp _ ((rebase V.secondPin (t.map (1 : V.secondPin.rootDatum.Aut)⁻¹)).starAction σ).val = _
    rw [inv_one, base_map_id]
    exact (one_mul ((rebase V.secondPin t).starAction σ).val).trans (mul_one _).symm

end DiagramOriginalDirection
end Langlands.Endoscopy.Weighted
