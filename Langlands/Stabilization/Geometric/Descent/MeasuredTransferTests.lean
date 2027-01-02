import Langlands.Stabilization.Geometric.Descent.MeasuredJointTest

/-! # Comparing measured entries by transfer of a common test -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

open GeometricRange Transfer

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {a : χ.OrbitalClass S}
    {d : RationalFibre q (A.semisimple (A.orbital a))} {p : RationalFibre.BoundedRep K d}
    (X : MeasuredOrbit.{0,0,0,0} p)
    {H : GlobalKGroup F} {Z : GlobalCentralTorus H} {ζ : Z.Character}
    {V : Finset (Place F)} {U : GeometricTests ζ V} {D : DistributionBasis ζ V U}
    (P : TestTransfer X.D D)

/-- The stable-side test is a transfer of an ordinary descendant test
supported on the component of the chosen lift. -/
def Transfers (f : T.space) (g : U.space) : Prop :=
  ∃ t : X.U.space, OnComponent (X.H.indices S X.l) t ∧
    (p.descendantSlice T.arch X.E).ambientGerm A .ordinary f =
      (p.descendantSlice T.arch X.E).descendantGerm X.D .ordinary t ∧ P.Match t g

namespace Line

variable {X} (L : X.Line e) (hQ : Q.toMultipleGroup.SimplyConnectedDerived)

include hQ in
theorem read_transfer (b : ↥D.Δ)
    (hu : ∀ i, P.image b = some i → (X.E.character χ).IsUnipotentPart S i.1)
    {f : T.space} {g : U.space} (hg : X.Transfers P f g) (hf : A.invariant e f = 1)
    (hz : ∀ v ∈ L.others (row X.D (P.image b)).support, v f = 0) :
    D.endoscopic b.val g = X.atLabel e (P.entry b) := by
  obtain ⟨t,ht,hft,htg⟩ := hg
  have hi : Isolates X.D L.index.val (row X.D (P.image b)).support
      ((↑L.scale⁻¹ : ℂ) • t) := by
    intro i hi
    rw [map_smul, smul_eq_mul]
    by_cases hk : i ∈ X.D.ΓunipAt (X.H.indices S X.l)
    · let j : ↥(X.D.ΓunipAt (X.H.indices S X.l)) := ⟨i,hk⟩
      have hj : X.R.ordinary j f = X.D.invariant i t := X.R.transport_eval _ hft
      rw [← hj]
      split
      next h =>
        rw [show j = L.index from Subtype.ext h, L.jordan, LinearMap.smul_apply, hf,
          smul_eq_mul, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      next h =>
        rw [hz _ ⟨j,⟨hi,fun he => h (congrArg Subtype.val he)⟩,rfl⟩, mul_zero]
    · rw [ht.zero i (P.support b hu i hi) hk, mul_zero,
        ite_eq_right (show i ≠ L.index.val from fun h => hk (h ▸ L.index.property))]
  have hh := hi.eval (e := P.image b)
  rw [map_smul, smul_eq_mul] at hh
  rw [P.eval _ _ htg b, L.evaluate hQ, TestTransfer.entry, ← hh, ← mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]

variable (hv : A.LocalVariation elliptic) (he : A.admissibleΓ e)
    (hs : A.semisimple e = A.semisimple (A.orbital a))
    {K' : ∀ i, Levels (G.component i).G} {a' : χ.OrbitalClass S}
    {d' : RationalFibre q (A.semisimple (A.orbital a'))} {p' : RationalFibre.BoundedRep K' d'}
    {Y : MeasuredOrbit.{0,0,0,0} p'} (N : Y.Line e)
    {H' : GlobalKGroup F} {Z' : GlobalCentralTorus H'} {ζ' : Z'.Character}
    {V' : Finset (Place F)} {U' : GeometricTests ζ' V'} {D' : DistributionBasis ζ' V' U'}
    (P' : TestTransfer Y.D D')

include L hQ hv he hs in
theorem transfer_zero (b : ↥D.Δ)
    (hu : ∀ i, P.image b = some i → (X.E.character χ).IsUnipotentPart S i.1)
    (ht : ∀ f ∈ T.adm, ∃ g, X.Transfers P f g ∧ D.endoscopic b.val g = 0) :
    X.atLabel e (P.entry b) = 0 := by
  have hl := L.aligned_of_scales L hQ (fun i => ⟨i,1,by rw [Units.val_one, one_smul]⟩)
  obtain ⟨f,hf,h1,h0,_⟩ := L.joint L hv he hs hs hl (row X.D (P.image b)).support ∅
  obtain ⟨g,hg,hb⟩ := ht f hf
  exact (L.read_transfer P hQ b hu hg h1 h0).symm.trans hb

include hQ hv he hs in
/-- Compare the two rational component sums using only identities on
transferred tests of the same ambient function. -/
theorem transfer_eq (hs' : A.semisimple e = A.semisimple (A.orbital a'))
    (hl : L.Aligned N) (b : ↥D.Δ) (b' : ↥D'.Δ)
    (hu : ∀ i, P.image b = some i → (X.E.character χ).IsUnipotentPart S i.1)
    (hu' : ∀ i, P'.image b' = some i → (Y.E.character χ).IsUnipotentPart S i.1)
    (c : ℂ) (ht : ∀ f ∈ T.adm, ∃ g g', X.Transfers P f g ∧ Y.Transfers P' f g' ∧
      D.endoscopic b.val g = c * D'.endoscopic b'.val g') :
    X.atLabel e (P.entry b) = c * Y.atLabel e (P'.entry b') := by
  obtain ⟨f,hf,h1,h0,h0'⟩ := L.joint N hv he hs hs' hl
    (row X.D (P.image b)).support (row Y.D (P'.image b')).support
  obtain ⟨g,g',hg,hg',hh⟩ := ht f hf
  rw [← L.read_transfer P hQ b hu hg h1 h0, ← N.read_transfer P' hQ b' hu' hg' h1 h0']
  exact hh

end Line
end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
