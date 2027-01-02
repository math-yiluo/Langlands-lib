import Langlands.Stabilization.Geometric.Descent.MeasuredLineEntry
import Langlands.Stabilization.Geometric.Descent.TransferColumn

/-! # Ordinary transfer columns from a measured rational presentation -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

open DistributionBasis.Block JordanSlice.GermTransport Transfer

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {a : χ.OrbitalClass S}
    {d : RationalFibre q (A.semisimple (A.orbital a))} {p : RationalFibre.BoundedRep K d}
    (X : MeasuredOrbit.{0,0,0,0} p) (hQ : Q.toMultipleGroup.SimplyConnectedDerived)

/-- An ambient basis carrying the transported vectors themselves. The
original descendant basis and its test transfers are retained. -/
structure Adapted where
  ambient : DistributionBasis χ S T
  R : (p.descendantSlice T.arch X.E).GermTransport ambient X.D .ordinary
  basis : R.BasisOn ((p.descendantSlice T.arch X.E).ordinaryFamily ambient (A.orbital a).1)
  ordinary : ∀ b, R.ordinary b = X.R.ordinary b

include hQ in
/-- Triviality of the local component group allows the measured block to
be installed without a preliminary change of descendant measures. -/
theorem adapted : Nonempty X.Adapted := by
  have hc := (X.R.compatible_iff_of_subsingleton (p.components hQ)).mpr X.measured.inner
  have hl : X.R.OrbitalLines (A.orbital a).1 (A.semisimple (A.orbital a)) := by
    refine ⟨X.R.testSpan_iff.mp X.measured.tests, fun b hp hs => ?_⟩
    obtain ⟨M,hr⟩ := X.measured.measures b hp hs
    exact ⟨M.scale, fun δ hd => div_eq_one.mpr (hr δ hd), M.label, M.scaled.symm⟩
  obtain ⟨w, ⟨_,hw,I⟩, _⟩ := (orbitalLines_iff hc X.measured.orbit).mp hl
  refine ⟨⟨assemble I.block.install, (X.R.rescale hw).onBlocks I.block.install,
    I.installed, fun b => ?_⟩⟩
  unfold JordanSlice.GermTransport.ordinary
  rw [onBlocks_transport, rescale_transport]

namespace Adapted

variable {X} (Y : X.Adapted) (L : X.Line e)

def label : Y.ambient.Γ := adjoin Y.R (p.components hQ) Y.basis L.index

def column : Column (Y.label hQ L) where
  H := X.H
  j := G.indices S p.i
  k := X.H.indices S X.l
  x := q.quotientAt S p.i p.s
  d := X.E.localDescendant S
  Z := X.E.center
  ζ := X.E.character χ
  U := X.U
  D := X.D
  J := p.descendantSlice T.arch X.E
  R := Y.R
  components := p.components hQ
  basis := Y.basis
  index := L.index
  jordan := rfl

theorem semisimple : Y.ambient.semisimple (Y.label hQ L) = A.semisimple (A.orbital a) := by
  apply Subtype.ext
  exact (Y.R.neutralLabels (p.components hQ) Y.basis L.index).property.trans X.measured.orbit.symm

theorem admissible (hs : A.semisimple e = A.semisimple (A.orbital a))
    (he : A.admissibleΓ e) : Y.ambient.admissibleΓ (Y.label hQ L) := by
  unfold DistributionBasis.admissibleΓ
  rw [Y.semisimple, ← hs]
  exact he

theorem invariant : Y.ambient.invariant (Y.label hQ L) = (L.scale : ℂ) • A.invariant e := by
  exact (Y.R.neutralLabels_apply (p.components hQ) Y.basis L.index).trans
    ((Y.ordinary _).trans L.jordan)

theorem entry {H : GlobalKGroup F} {Z : GlobalCentralTorus H} {ζ : Z.Character}
    {V : Finset (Place F)} {U : GeometricTests ζ V} {D : DistributionBasis ζ V U}
    (P : TestTransfer X.D D) (b : ↥D.Δ) :
    X.atLabel e (row X.D (P.image b)) =
      (L.scale : ℂ) * P.entry b (Y.column hQ L).index.val :=
  L.evaluate hQ _

end Adapted

variable {P : CoefficientSystem.{0,0,0,0} F} {W : P.Resolved}
    (h : X.problem ∈ W.cases) {t : RationalFibre q (A.semisimple e)} (ht : d.val = t.val)
    (hb : X.R.BasisOn ((p.descendantSlice T.arch X.E).ordinaryFamily A e.1))

/-- When the ambient basis is already adapted, use the given label and
its bounded representative directly. -/
def innerSlice (h : X.problem ∈ W.cases)
    (hb : X.R.BasisOn ((p.descendantSlice T.arch X.E).ordinaryFamily A e.1)) :
    InnerSlice W (p.reindex ht) where
  H := X.H
  l := X.l
  E := X.E
  U := X.U
  D := X.D
  C := X.C
  mem := h
  closed := X.measured.inner
  R := X.R
  basis := hb

def innerLine : X.Line e where
  index := (Column.ofInner (X.innerSlice ht h hb) hQ).index
  scale := 1
  jordan := by
    rw [Units.val_one, one_smul]
    exact ((X.innerSlice ht h hb).jordan hQ).symm

theorem inner_entry (f : X.D.Γ → ℂ) :
    X.atLabel e f = f (Column.ofInner (X.innerSlice ht h hb) hQ).index.val := by
  rw [(X.innerLine hQ h ht hb).evaluate hQ]
  exact one_mul _

end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
