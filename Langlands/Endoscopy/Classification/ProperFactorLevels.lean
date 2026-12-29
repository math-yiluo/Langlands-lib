import Langlands.Endoscopy.Classification.ProperPairCharts
import Langlands.Endoscopy.Classification.CharacterLevels

/-! # Connected character tests on an ordered factor of full degree -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet HarmonicAnalysis SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} (R : D.Operators) (p : B.Presentation x)

/-- Observe separately each character at the upper key and each ordinary
induction from the residual support, before choosing any weights. -/
def factorValues : SchwartzBruhat (B.group x).X →ₗ[ℂ]
    (((B.packet x).Support → ℂ) × (p.Class → ℂ)) :=
  (B.characterValues x).prod (LinearMap.pi fun c =>
    Character.distribution (B.group x).haar (R.ind p c) (R.adm p c))

/-- The same unnormalized sum on the two sides, with the two Arthur signs. -/
def FactorTest (f : SchwartzBruhat (B.group x).X) : Prop :=
  B.weightRow x (B.P x).sArthur (R.factorValues p f).1 =
    B.weightRow p.residual (B.P p.residual).sArthur (R.factorValues p f).2

structure FactorLevel where
  level : OpenSubgroup (B.group x).X
  compact : IsCompact (level : Set (B.group x).X)
  basis : LocalGroup.CosetBasis (H := B.group x) (R.factorValues p) 0 level compact

namespace FactorLevel

theorem exists_inside (U : OpenSubgroup (B.group x).X) :
    ∃ C : R.FactorLevel.{u,v,w,i,g,r,o,a} p, C.level ≤ U := by
  obtain ⟨V,hv,hc,h⟩ := LocalGroup.CosetBasis.exists_level (H := B.group x) (R.factorValues p) 0 U
  exact ⟨⟨V,hc,(h V le_rfl hc).some⟩,hv⟩

variable {R p} (C : R.FactorLevel.{u,v,w,i,g,r,o,a} p)

theorem bound : C.basis.n ≤ Fintype.card (B.packet x).Support + Fintype.card p.Class := by
  simpa only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] using C.basis.bound

def Tests : Prop := ∀ j, R.FactorTest p (C.basis.test j).val

theorem tests_iff : C.Tests ↔ ∀ f : (B.group x).SideTest 0, R.FactorTest p f.val := by
  let L : (((B.packet x).Support → ℂ) × (p.Class → ℂ)) →ₗ[ℂ] ℂ :=
    (B.weightRow x (B.P x).sArthur).comp (LinearMap.fst ℂ _ _) -
      (B.weightRow p.residual (B.P p.residual).sArthur).comp (LinearMap.snd ℂ _ _)
  have e := C.basis.detects L
  simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, sub_eq_zero] at e
  exact e.symm

end FactorLevel

namespace SliceChart
variable {R p} (C : SliceChart.{u,v,w,i,g,r,o,a} R p)

def Connected : Prop :=
  ∀ h : B.S.ConnectedTest (B.P x).group, B.S.connectedValue (B.P x) (B.packet x) h =
    B.S.connectedValue (B.P p.residual) (B.packet p.residual) (C.slice h)

/-- The ordinary trace formula evaluates the second column of characters.
The component indices of the two packet sums agree. -/
theorem factorTest_iff (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (h : B.S.ConnectedTest (B.P x).group) :
    R.FactorTest p h.val ↔ B.S.connectedValue (B.P x) (B.packet x) h =
      B.S.connectedValue (B.P p.residual) (B.packet p.residual) (C.slice h) := by
  let := C.nonarch
  let := C.countable
  let := C.gl
  let := C.residual
  have he : (R.factorValues p h.val).2 = B.characterValues p.residual (C.slice h).val := by
    funext c
    exact C.chart.trace_full ord c (R.adm p c) h.val
  have hk : B.C.kind (B.P p.residual).group = B.C.kind (B.P x).group :=
    (p.proper C.hp).residual_kind
  have hn : (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ ≠ 0 := by
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  rw [FactorTest,he]
  simp only [ECR.Spectrum.connectedValue, ECR.Spectrum.distribution, zero_add, hk]
  exact ⟨fun e => congrArg ((↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * ·) e,
    fun e => mul_left_cancel₀ hn e⟩

theorem connected_iff (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (V : R.FactorLevel.{u,v,w,i,g,r,o,a} p) : C.Connected ↔ V.Tests := by
  rw [V.tests_iff]
  constructor
  · intro H f
    let h : B.S.ConnectedTest (B.P x).group := ⟨f.val,fun z hz => f.property z (by
      change (if z ∈ (B.group x).identity then (0 : ZMod 2) else 1) ≠ 0
      rw [ite_eq_right hz]
      exact one_ne_zero)⟩
    exact (C.factorTest_iff ord h).mpr (H h)
  intro H h
  let f : (B.group x).SideTest 0 := ⟨h.val,fun z hz => h.property z (fun e => hz (ite_eq_left e))⟩
  exact (C.factorTest_iff ord h).mp (H f)

theorem connected_of_realizes (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (hr : ∃ N, R.Realizes p N) : C.Connected := by
  let := C.nonarch
  let := C.countable
  let := C.gl
  let := C.residual
  obtain ⟨d,hd⟩ := ((p.proper C.hp).realizes_iff R.linear (R.model p)).mp hr
  intro h
  have e := ProperInduction.OriginChart.assigned_pad.{u,v,w,i,g,r,o} C.chart d hd ord 0 h.val
  rw [map_zero] at e
  exact e

end SliceChart
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
