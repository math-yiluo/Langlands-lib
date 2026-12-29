import Langlands.Endoscopy.Classification.ProperPairOrbits
import Langlands.Representation.Tensor.FiniteEquivalences

/-! # Character evaluation at a single inducing block -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet HarmonicAnalysis MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {p : B.Presentation x} {b : B.C.Block}

namespace SliceChart
variable (C : SliceChart.{u,v,w,i,g,r,o,a} R p)

/-- The coordinate is the block at the unique inducing place. -/
structure Single (C : SliceChart.{u,v,w,i,g,r,o,a} R p) (b : B.C.Block) : Prop where
  one : p.t = 1
  label : p.gl ⟨0,C.hp⟩ = b

namespace Single
variable {C} (H : C.Single b)

private abbrev uniqueIndex : Unique (Fin p.t) := by
  have e := H.one
  exact ⟨⟨⟨0,C.hp⟩⟩,fun k => Fin.ext (by change k.val = 0; omega)⟩

/-- Evaluation is a topological group isomorphism. -/
def coord : C.glSpace ≃ₜ* (R.linear.group (B.C.dim b)).X := by
  obtain ⟨ht,rfl⟩ := H
  letI := (show C.Single (p.gl ⟨0,C.hp⟩) from ⟨ht,rfl⟩).uniqueIndex
  let G := fun j => (R.linear.group (B.C.dim (p.gl j))).X
  exact { toMulEquiv := MulEquiv.piUnique G
          continuous_toFun := (Homeomorph.piUnique G).continuous
          continuous_invFun := (Homeomorph.piUnique G).symm.continuous }

/-- The external tensor action is the pullback of the block action. -/
def equiv : ((p.proper C.hp).glModel R.linear).Equiv
    (((R.linear.group (B.C.dim b)).model (R.linear.rep b)).representation.comp
      H.coord.toMonoidHom) := by
  obtain ⟨ht,rfl⟩ := H
  letI := (show C.Single (p.gl ⟨0,C.hp⟩) from ⟨ht,rfl⟩).uniqueIndex
  refine Representation.Equiv.mk (PiTensorProduct.subsingletonEquiv (R := ℂ) (⟨0,C.hp⟩ : Fin p.t)) ?_
  intro z
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    MonoidHom.comp_apply, ProperInduction.glModel, FiniteTensor.external_tprod]
  erw [PiTensorProduct.subsingletonEquiv_apply_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

/-- Compatibility between the measure in the ordinary chart and the
fixed Haar measure at the block. -/
def Normalized : Prop :=
  letI := C.nonarch
  letI := C.countable
  letI := C.gl
  MeasurePreserving H.coord C.chart.dg (R.linear.group (B.C.dim b)).haar

def tests := (Hecke.TestFunction.pullback H.coord.toHomeomorph).symm

theorem theta (hn : H.Normalized) (f : SchwartzBruhat C.glSpace) :
    C.theta f = (R.linear.group (B.C.dim b)).theta (R.linear.rep b) (H.tests f) := by
  let := C.nonarch
  let := C.countable
  let := C.gl
  let := C.chart.haar
  have ha := (p.proper C.hp).glModel_admissible R.linear
  have hb := isAdmissible_of_equiv H.equiv ha
  have he := Character.distribution_eq_of_equiv C.chart.dg ha hb H.equiv
  have hf := Character.distribution_pullback H.coord C.chart.dg _ hn _
    (R.linear.rep b).property hb (H.tests f)
  rw [tests, LinearEquiv.apply_symm_apply] at hf
  exact (LinearMap.congr_fun he f).trans hf

end Single
end SliceChart
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
