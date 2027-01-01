import Langlands.Stabilization.Geometric.Descent.AdelicTransferMatch
import Langlands.Stabilization.Geometric.Descent.UnipotentRowSource
import Langlands.Stabilization.Geometric.Descent.ProperTransport
import Langlands.Stabilization.Geometric.Descent.TamagawaIso
import Langlands.Stabilization.Elliptic.GaloisTransfer.CentreModels

/-! # Arthur's coefficients at the unipotent sources -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

universe s

namespace Langlands.Stabilization.Geometric.Descent

open Coefficient Elliptic GroupScheme.AlgebraicFundamentalGroup

variable {F : Type} [Field F] [NumberField F]

open private ExtensionWeight.untwisted from Langlands.Stabilization.Geometric.Descent.ExtensionWeight

namespace Parameter.RationalTerm

section Ordinary

variable {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
  {a : W → ComplexGL L.untwisted.n} {D : EndoscopicDatum L.untwisted a}

/-- Comparing the fixed centres suffices in the ordinary case, including a
possibly nontrivial cocycle. -/
theorem ratio (A : GlobalData F D) (hc : Endoscopy.Data.center L ≤ D.dual) :
    arthurCoefficient A = kottwitzCoefficient A := by
  have hu : fixedG L.untwisted ≤ fixedH D := fun x hx =>
    ⟨hc (Delta.fixedG_le_center L.untwisted hx), Delta.fixedG_centralizes_group D hx⟩
  have hn : neutral (fixedH D) = neutral (fixedG L.untwisted) :=
    le_antisymm (Delta.neutral_fixedH_le A.elliptic)
      (Delta.neutral_le_neutral ((Delta.neutral_le _).trans hu))
  have he : componentOrder (fixedG L.untwisted) * barredCentreOrder D =
      componentOrder (fixedH D) := by
    rw [barredCentreOrder, ← Delta.neutral_relIndex, ← Delta.neutral_relIndex (fixedH D), hn]
    exact Subgroup.relIndex_mul_relIndex _ _ _ (Delta.neutral_le _) hu
  obtain ⟨_, _, _, hg, hh, _, hp, _⟩ := fixedCoordinates A
  have hpos : (componentOrder (fixedG L.untwisted) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [arthurCoefficient, ExtensionWeight.untwisted, kottwitzCoefficient, k]
  unfold CentreModel.tau CentreModel.kernelOrder tauOne
  rw [← hg, ← hh, ← he, Nat.cast_mul, Nat.cast_one, inv_one, one_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

end Ordinary

variable {C : Component F} {x : C.points} (P : RationalTerm.{s} C x)

/-- Character coordinates at the actual Galois triple. -/
def coordinates : P.B.D.Coordinates :=
  (GaloisTransfer.triple_coefficient P.N P.hI (chosenChoice F P.I P.hI) P.B).1.some

/-- The ordinary coefficient data obtained by pulling back the extension
along its projection. -/
def data : GlobalData F P.B.D.auxiliary := P.B.D.dictionary P.B.elliptic P.coordinates

theorem centre_le : Endoscopy.Data.center P.R ≤ P.B.D.dual := by
  let := C.reductive.isAffineHom
  intro z hz
  obtain ⟨u, _, rfl⟩ := (GaloisTransfer.mem_center_iff P.N P.hI
    (P.E.centralizerChoice P.hi P.hI) z).mp hz
  exact P.h.2.1 ⟨u, rfl⟩

theorem arthur_eq_weight : (arthurCoefficient P.data : ℂ) = P.weight := by
  have hc : Endoscopy.Data.center (P.R.weilPullback P.B.D.projection.toMonoidHom) ≤
      P.B.D.auxiliary.dual := by
    rw [P.B.D.auxiliary_dual, Endoscopy.Data.center, dual_weilPullback]
    exact P.centre_le
  have h := (GaloisTransfer.triple_coefficient P.N P.hI (chosenChoice F P.I P.hI) P.B).2
    P.coordinates (chosenChoice F P.B.H P.B.quasiSplit.isConnectedReductive)
  rw [ratio P.data hc, data, (P.B.D.comparison P.B.elliptic P.coordinates).2.2, h.2.2.2.2]
  unfold weight
  push_cast
  rfl

private theorem principal_group (hp : P.B.D.dual = P.R.dual) : P.B.D.group = P.R.group := by
  apply le_antisymm P.B.D.le
  rintro ⟨g,σ⟩ hg
  obtain ⟨y, hy⟩ := P.B.D.onto σ
  have hm : y⁻¹ * g ∈ P.B.D.dual := by
    rw [hp]
    change (y⁻¹ * g, 1) ∈ P.R.group
    simpa using P.R.group.mul_mem (P.R.group.inv_mem (P.B.D.le hy)) hg
  have h := P.B.D.group.mul_mem hy ((P.B.D.mem_dual_iff _).mp hm)
  simpa using h

/-- For the principal triple the two centre models compute the same
Tamagawa factor and every automorphism is inner. -/
theorem weight_principal (hp : P.B.D.dual = P.R.dual) : P.weight = 1 := by
  have ho : Nat.card P.B.D.Out = 1 := by
    change P.B.D.outKernel.relIndex P.B.D.aut = 1
    apply Subgroup.relIndex_eq_one.mpr
    intro y hy
    exact (P.h.outKernel_iff hy).mpr (hp.symm ▸ hy.1)
  have he : P.B.D.centre = Endoscopy.Data.center P.R := by
    rw [ExtensionDatum.centre, Endoscopy.Data.center, hp]
  let b := chosenChoice F P.B.H P.B.quasiSplit.isConnectedReductive
  have hh := GaloisTransfer.tripleTau_eq_groupTau P.B b P.coordinates.H
  have hag : ∀ M : CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) P.B.D.group P.B.D.centre,
      M.tau = groupTau (chosenChoice F P.I P.hI) := by
    rw [P.principal_group hp, he]
    exact GaloisTransfer.tau_eq_groupTau_of_dualModel P.N P.hI _
  have ht : tamagawaFactor b = tamagawaFactor (chosenChoice F P.I P.hI) :=
    hh.symm.trans (hag P.coordinates.H)
  rw [weight, ho, ht, mul_inv_cancel₀ (tamagawaFactor_ne_zero _), Nat.cast_one, inv_one, one_mul]

end Parameter.RationalTerm

namespace UnipotentSource

open GeometricRange

attribute [local instance] EllipticRepresentatives.group EllipticRepresentatives.topology
  EllipticRepresentatives.localGroup EllipticRepresentatives.localTopology

variable {C : Component F} {x : C.points} {A : CoefficientCase.{0,0,0,0} F}
    (V : WeightCoordinates (A := A.setting) A.C.proper) (P : Parameter.RationalTerm.{s} C x)

/-- A proper source has compatible dual centres and outer groups under
central extension. A residual source uses the full dual group. -/
def WeightMatch : Index A → Prop
  | .inl i => Nonempty (ExtensionWeight P.data (V.data i.val.val.1.1))
  | .inr _ => P.B.D.dual = P.R.dual

theorem weight_eq (i : Index A) (h : WeightMatch V P i) : weight i = P.weight := by
  cases i with
  | inl i =>
    obtain ⟨e⟩ := h
    change ((A.C.proper.aux i.val.val.1.1).weight : ℂ) = _
    rw [V.weight, ← e.coefficient, P.arthur_eq_weight]
  | inr _ => exact (P.weight_principal h).symm

end UnipotentSource

end Langlands.Stabilization.Geometric.Descent
