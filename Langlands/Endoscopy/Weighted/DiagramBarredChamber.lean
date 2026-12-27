import Langlands.Endoscopy.Weighted.DiagramBarredReflection
import Langlands.LinearAlgebra.LeviCorootSpan
import Langlands.LinearAlgebra.SimpleReflectionWords

/-! # Choosing the barred chamber by the ambient sum of positive coroots -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open GroupScheme.BasedBorelExponent
open Langlands.LinearAlgebra.DominantTriangular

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
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient

variable (V : DiagramOriginalDirection Q P)

/-- A base for the centralizer torus dominant on a lift of the ambient
sum of positive coroots, specified by its values on all roots. -/
def IsAmbientChamber {M N : BasedDatum.{0,0,0}} (C : DiagramReferenceCoordinates D M N)
    (t : V.secondPin.rootDatum.Base) : Prop :=
  ∃ y : cocharacterLattice ((𝕋).obj Q.torus.W),
    (∀ i, M.datum.root' i (C.fixed Q y) = 2 * M.base.height i) ∧
    ∀ k ∈ t.support, 0 ≤ V.secondPin.rootDatum.root' k y

/-- Choose the chamber and the barred pinning before specifying the root
table or the simply connected covers. -/
theorem exists_ambient_chamber {M N : BasedDatum.{0,0,0}}
    (C : DiagramReferenceCoordinates D M N) (hb : C.θ.indexEquiv '' M.simple = M.simple) :
    ∃ t, V.IsAmbientChamber C t ∧ Nonempty (V.Barred t) := by
  let := Fintype.ofFinite M.I
  let ν := positiveCorootSum M.datum M.base
  have he : ∀ i, i ∈ M.base.support ↔ C.θ.indexEquiv i ∈ M.base.support := by
    intro i
    change i ∈ M.simple ↔ C.θ.indexEquiv i ∈ M.simple
    nth_rw 2 [← hb]
    exact (C.θ.indexEquiv.injective.mem_set_image).symm
  have hf : diagramTwist (D := M) C.θ ν = ν := by
    apply C.θ.coweightEquiv.injective
    rw [diagramTwist, LinearEquiv.apply_symm_apply]
    exact (positiveCorootSum_coweightMap M.base M.base C.θ he).symm
  obtain ⟨c⟩ := diagramUnramifiedCoordinates Q C
  obtain ⟨y, hy⟩ := (c.image ν).mpr hf
  let q := V.secondPin.toSplitPinning
  let := q.isReduced
  let : Module.IsTorsionFree ℤ (characterLattice q.torus) :=
    (LinearMap.IsPerfPair.bijective_left q.rootDatum.toLinearMap).injective.moduleIsTorsionFree
      _ (fun r x => map_smul q.rootDatum.toLinearMap r x)
  let : Module.IsTorsionFree ℤ (cocharacterLattice q.torus) :=
    (LinearMap.IsPerfPair.bijective_left q.rootDatum.flip.toLinearMap).injective.moduleIsTorsionFree
      _ (fun r x => map_smul q.rootDatum.flip.toLinearMap r x)
  let : q.rootDatum.flip.IsReduced := RootPairing.instFlipIsReduced q.rootDatum
  obtain ⟨b, h⟩ := Langlands.LinearAlgebra.exists_base_coroot_nonneg q.rootDatum.flip
    (q.rootDatum.flip.toLinearMap y)
  refine ⟨b.flip, ⟨y, fun i => ?_, h⟩, V.exists_barred b.flip⟩
  rw [hy]
  exact pairing_root_positiveCorootSum M.datum M.base i

variable {V} {t : V.secondPin.rootDatum.Base} (R : V.Barred t)
  (s : (firstPin Q).rootDatum.Base) {a m b : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData (sourcePinned Q s) a m b R.group}
  {C : DiagramReferenceCoordinates D L.D (sourcePinned Q s).datum}

/-- The signed root test and the chosen chamber give a positive original
root above each simple barred root. -/
theorem Barred.positive
    (ht : ∀ u : R.group.datum.Y, C.fixed Q (R.comparison.e.coweightEquiv u) = L.C.g u)
    (ch : V.IsAmbientChamber C t)
    {u₀ : (sourcePinned Q s).datum.X →+ Additive Ωˣ}
    (hc : HasDiagramCentralizerRoots L.C u₀) :
    ∀ j ∈ R.group.datum.simple, ∃ α, L.D.datum.root α ∈ positiveCone L.D.datum L.D.base ∧
      R.group.datum.datum.root' j = (L.D.datum.root' α).comp L.C.g := by
  obtain ⟨y, hy, hd⟩ := ch
  intro j hj
  have hm : R.group.datum.datum.root' j ∈ Set.range R.group.datum.datum.root' :=
    ⟨j, rfl⟩
  rw [hc] at hm
  obtain ⟨α, _, hα⟩ := hm
  refine ⟨α, ?_, hα.symm⟩
  apply (Langlands.LinearAlgebra.WeylCharacter.isPos_iff_mem L.D.base α).mp
  apply L.D.base.isPos_iff'.mpr
  obtain ⟨k, rfl⟩ := R.comparison.e.indexEquiv.surjective j
  have hk := hd k ((R.comparison.based k).mpr hj)
  change 0 ≤ (rebase V.secondPin t).toSplitPinning.rootDatum.root' k y at hk
  rw [← R.comparison.e.root'_coweightEquiv] at hk
  change 0 ≤ R.group.datum.datum.root' (R.comparison.e.indexEquiv k)
    (R.comparison.e.coweightEquiv.symm y) at hk
  rw [← hα, LinearMap.comp_apply, ← ht, LinearEquiv.apply_symm_apply, hy] at hk
  omega

/-- Build the parabolic cover from the ambient chamber, the original
pinning and the signed root test, with the orbit representatives and
lengths specified in the table. -/
def Barred.parabolicCover {v₀ : DiagramPinned F (SeparableClosure F)}
    (ht : ∀ u : R.group.datum.Y, C.fixed Q (R.comparison.e.coweightEquiv u) = L.C.g u)
    (ch : V.IsAmbientChamber C t) (E : DiagramOriginalBorel T C)
    (ep : RootPairing.Equiv E.pin.rootDatum L.D.datum)
    (he : ∀ y, ep.coweightEquiv y = C.source y ≫ E.chart.hom)
    (hb : L.T.θ.indexEquiv '' L.D.simple = L.D.simple)
    (hp : C.projection = L.T.π)
    {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (hr : DiagramReferenceRegular L C Q.coordinate.ν gamma)
    (π : v₀.group ⟶ R.group.group) (κ : RootPairing.Equiv L.E.datum v₀.datum.datum)
    (index : v₀.datum.I ≃ R.group.datum.I)
    (cover : IsDiagramLieCover v₀.pin R.group.pin π (L.C.e.comp κ.coweightEquiv.toLinearMap) index)
    (based : ∀ i, i ∈ v₀.datum.simple ↔ index i ∈ R.group.datum.simple)
    (indivisible : ∀ i, ¬DiagramHasHalfRoot L.C (L.P.ambient i))
    (period : ∀ i, Function.minimalPeriod L.T.θ.indexEquiv (L.P.ambient i) = L.P.d i) :
    DiagramParabolicCover L v₀ :=
  let c := Classical.choice (diagramUnramifiedCoordinates Q C)
  let d := Classical.choice (diagramUnramifiedDifferential c)
  let hc := (DiagramReferenceRegular.regular d hp hr).1
  DiagramParabolicCover.ofReflections π κ index cover based (R.positive s ht ch hc)
    hb indivisible period (R.reflections s L C ht E ep he hb) hc

end DiagramOriginalDirection

end Langlands.Endoscopy.Weighted
