import Langlands.Shimura.Unitary.HarrisClozelChartTransition
import Langlands.Shimura.Unitary.HarrisClozelChartLevels
import Langlands.Shimura.Unitary.HarrisClozelUnitaryGoodLevels
import Langlands.Shimura.Unitary.KottwitzIntegralChartLocalImage

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance high] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

open NumberField Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct NumberField

namespace Langlands.Shimura.HarrisClozel
open KottwitzUnramified CentralSimpleUnitaryData

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} {q : Global.FinitePlace ℚ}
  {c d : UnramifiedChart D.toSecondKindInvolution q n}

private theorem level_eq_of_order_eq (h : divisionChartOrder D c = divisionChartOrder D d) :
    c.level = d.level := by
  ext g
  change g.val.1.val ∈ divisionChartOrder D c ∧ g.val.1.inv ∈ divisionChartOrder D c ↔
    g.val.1.val ∈ divisionChartOrder D d ∧ g.val.1.inv ∈ divisionChartOrder D d
  rw [h]

variable [FiniteDimensional F A]

private theorem level_eq_of_integral (hc : c.isIntegralIn (divisionIntegralBasis F A))
    (hd : d.isIntegralIn (divisionIntegralBasis F A)) : c.level = d.level := by
  apply level_eq_of_order_eq
  ext x
  exact (hc x).trans (hd x).symm

/-- The chart gives the same local orders as the good chart used to define
the levels on the two sides of the trace comparison. -/
def IsTraceChart (c : UnramifiedChart D.toSecondKindInvolution q n) : Prop :=
  ∃ hq : IsDivisionGoodPlace D q, SameChartOrders c (divisionGoodChart D hq)

theorem isTraceChart_good (hq : IsDivisionGoodPlace D q) : IsTraceChart (divisionGoodChart D hq) :=
  ⟨hq, fun _ _ => Iff.rfl⟩

variable [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [IsScalarTower E F A]
  [Algebra ℚ (Adeles E)]

theorem IsTraceChart.integral (hc : IsTraceChart c) : c.isIntegralIn (divisionIntegralBasis F A) := by
  obtain ⟨hq, h⟩ := hc
  intro x
  change x ∈ divisionChartOrder D c ↔ _
  rw [SameChartOrders.divisionOrder _ _ h]
  exact divisionGoodChart_isIntegralIn D hq x

theorem IsTraceChart.division (hc : IsTraceChart c) :
    divisionRationalChartLevel D c = divisionGoodLevels D (.inr q) := by
  obtain ⟨hq, h⟩ := hc
  rw [divisionGoodLevels_of_isDivisionGoodPlace D hq]
  exact SameChartOrders.divisionLevel _ _ h

theorem IsTraceChart.unitary (hc : IsTraceChart c) :
    unitaryLevel c = unitaryGoodLevels D (.inr q) := by
  obtain ⟨hq, h⟩ := hc
  rw [unitaryGoodLevels_of_isDivisionGoodPlace D hq]
  unfold unitaryLevel
  rw [level_eq_of_order_eq (SameChartOrders.divisionOrder _ _ h)]

variable [Module.Finite ℚ A] (D)

/-- A conclusion valid for all trace charts at almost all rational places
holds for every chart compatible with a fixed compact open adelic level,
away from a finite set of primes depending on the level. -/
theorem exists_finset_of_eventually_traceChart
    (P : ∀ q : Global.FinitePlace ℚ, UnramifiedChart D.toSecondKindInvolution q n → Prop)
    (hP : ∀ᶠ q in cofinite, ∀ c, IsTraceChart c → P q c)
    (K : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints) :
    ∃ S : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ S →
      ∀ c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n,
        D.IsChartLevelComponent p K c → P (rationalPrimePlace p) c := by
  classical
  obtain ⟨T, hT⟩ := exists_integralChart_localImage_of_cofinite (divisionIntegralBasis F A) D
    (eventually_isDivisionGoodPlace D) K
  have h := eventually_cofinite.mp ((eventually_sameChartOrders D).and hP)
  let e : Global.FinitePlace ℚ ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  refine ⟨T ∪ h.toFinset.image (fun v => (e v).1), ?_⟩
  intro p hp hnot c hc
  have hbad : rationalPrimePlace p ∉ h.toFinset := by
    intro hb
    apply hnot
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hb,
      congrArg Subtype.val (e.apply_symm_apply ⟨p, hp.out⟩)⟩)
  obtain ⟨hs, hPc⟩ := not_not.mp (fun hb => hbad (h.mem_toFinset.mpr hb))
  obtain ⟨hu, t, ht, he⟩ := hT p (fun hm => hnot (Finset.mem_union_left _ hm))
  have hq : IsDivisionGoodPlace D (rationalPrimePlace p) := ⟨hu, t, ht⟩
  have hct : c.level = t.level := by
    rw [D.chartLevel_eq_map_finiteLocalMap p K c hc]
    apply SetLike.coe_injective
    rw [he]
    simp only [localSplit_apply_fst]
    rfl
  apply hPc
  refine ⟨hq, hs _ _ ?_⟩
  unfold unitaryLevel
  rw [hct, level_eq_of_integral ht (divisionGoodChart_isIntegralIn D hq)]

end Langlands.Shimura.HarrisClozel
