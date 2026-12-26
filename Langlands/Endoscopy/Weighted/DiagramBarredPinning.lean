import Langlands.Endoscopy.Weighted.DiagramActualPinnings
import Langlands.Endoscopy.Weighted.DiagramStandardLevi
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Reductive.StarActionQuasiSplitProof
import Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerProof

/-! # Rational chamber and comparison on the barred side -/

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

namespace DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient

variable (V : DiagramOriginalDirection Q P)

/-- The intersected model makes the endoscopic centralizer quasi-split. -/
theorem source_quasiSplit (Q : DiagramUnramified O ε) (s : (firstPin Q).rootDatum.Base) :
    IsQuasiSplit (sourcePinned Q s).group :=
  Q.pair.ME.isQuasiSplit_of_reductive_model Q.pair.redE
    (Q.pair.modelE.1.isConnectedReductive_algebraMap 𝓀[F])

include V in
theorem target_quasiSplit : IsQuasiSplit P.D :=
  V.model.model.isQuasiSplit_of_reductive_model
    ((V.model.reductive.isConnectedReductive_algebraMap F).of_iso V.model.model.genericIso.symm)
    (V.model.reductive.isConnectedReductive_algebraMap 𝓀[F])

/-- Pinning with a rational chamber, and a based comparison from the
pinning on the neutral fixed torus. -/
structure Barred (t : V.secondPin.rootDatum.Base) where
  pin : GaloisPinningData F (SeparableClosure F) P.D
  stable : ∀ σ, (pin.starAction σ).val = pin.galoisAction σ
  comparison : DiagramStarComparison (rebase V.secondPin t) pin

theorem exists_barred (t : V.secondPin.rootDatum.Base) : Nonempty (V.Barred t) := by
  obtain ⟨d, hd⟩ := starActionQuasiSplit F P.D V.target_quasiSplit
  obtain ⟨_, _, e, _, _, hb, hs⟩ := StarActionIndependence.starActionIndependence F Ω P.D
    (rebase V.secondPin t) d
  exact ⟨d, hd, e, hb, hs⟩

namespace Barred
variable {V} {t : V.secondPin.rootDatum.Base} (R : V.Barred t)

def group : DiagramPinned F Ω where
  group := P.D
  pin := R.pin

theorem chamber : R.group.RationalChamber := fun σ => (R.stable σ).symm

theorem inner : DiagramInnerComparison R.comparison.pinned.groupIso := by
  let : IsAlgClosed Ω := inferInstance
  exact R.comparison.innerComparison

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem base_injective {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (p : GaloisPinningData F Ω M) :
    Function.Injective (fun b : p.rootDatum.Base => b.support) := by
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
  rw [RootPairing.Base.mk.injEq]
  exact h

theorem base : R.pin.base.map (RootPairing.Equiv.symm _ _ R.comparison.e) = t := by
  classical
  apply base_injective V.secondPin
  change R.pin.base.support.image R.comparison.e.indexEquiv.symm = t.support
  ext i
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact (R.comparison.based _).mpr (by rw [Equiv.apply_symm_apply]; exact hk)
  · intro hi
    exact ⟨_, (R.comparison.based i).mp hi, Equiv.symm_apply_apply _ i⟩

variable (s : (firstPin Q).rootDatum.Base) {a m b : DiagramPinned F (SeparableClosure F)}

/-- Compute the two star comparisons for Lie data expressed on the
endoscopic centralizer and the barred pinning. -/
def centralizers (L : DiagramLieData (sourcePinned Q s) a m b R.group)
    (C : DiagramReferenceCoordinates D L.D (sourcePinned Q s).datum)
    (hs : ∀ u : (sourcePinned Q s).datum.Y, C.endoscopic Q u = u)
    (ht : ∀ u : R.group.datum.Y, C.fixed Q (R.comparison.e.coweightEquiv u) = L.C.g u) :
    V.CentralizerData L C where
  left := (1 : (firstPin Q).rootDatum.Aut)
  right := R.comparison.e
  first := fun u => (hs _).trans ((1 : (firstPin Q).rootDatum.Aut).coweightEquiv.symm_apply_apply u)
  second := ht
  starLeft := by
    intro σ
    have h : s.map (1 : (firstPin Q).rootDatum.Aut) = s := by
      classical
      apply base_injective (firstPin Q)
      exact Finset.image_id
    unfold leftPin
    change _ = ((rebase (firstPin Q) (s.map (1 : (firstPin Q).rootDatum.Aut))).starAction σ).val.comp _
    rw [h]
    exact (one_mul ((rebase (firstPin Q) s).starAction σ).val).trans (mul_one _).symm
  starRight := by
    intro σ
    unfold rightPin
    change R.comparison.e.comp ((rebase V.secondPin
      (R.pin.base.map (RootPairing.Equiv.symm _ _ R.comparison.e))).starAction σ).val = _
    have hb : R.pin.base.map
        (RootPairing.Equiv.symm V.secondPin.rootDatum R.pin.rootDatum R.comparison.e) = t :=
      R.base
    rw [hb]
    exact R.comparison.star σ

end Barred
end DiagramOriginalDirection
end Langlands.Endoscopy.Weighted
