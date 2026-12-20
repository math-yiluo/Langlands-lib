import Langlands.Endoscopy.Weighted.InducedRegularProof
import Langlands.Endoscopy.Weighted.StandardTransfer
import Langlands.Endoscopy.Weighted.DescentRows

/-! # Exclusion by disjointness from the twisted unit -/

noncomputable section
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t e l a b i j k z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Tests.{u,v}}

/-- The span of regular distributions with representatives whose rational
conjugacy classes miss the twisted hyperspecial coset. -/
def offUnitSpan (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (R : Ordinary A) (T : OrbitalTopology R) :=
  Submodule.span ℂ {γ : Module.Dual ℂ A.Q | ∃ δ H z,
    @IsUnitEvaluation.{u,v,e,t,l} F _ _ _ _ A R T.topX γ δ H z ∧
      ∀ g, R.space.conj g δ ∉ R.coset}

theorem offUnitSpan_le_ker (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (R : Ordinary A) (T : OrbitalTopology R) :
    offUnitSpan.{u,v,t,e,l} F R T ≤ LinearMap.ker R.r := by
  let _ := T.topX
  have _ := T.t2
  apply Submodule.span_le.mpr
  rintro γ ⟨δ, H, z, hev, hmiss⟩
  obtain ⟨U, hK, ho, L, _, _, _, σ, hH, _, _, _, _, dg, dh, dh', _, _, ν, ν', C, ω, hω,
    V, _, _, _, Φ, a, height, hv, _, _, _, _, _, hJ, _⟩ := hev
  obtain ⟨htest, hlc, hcs⟩ := (unitTest A R T.space).2 U hK ho
  have hz : twistedIntegrand R.space δ H hH ω hω (U.test R.space)
      (fun g => twistedWeight Φ a (height g)) hv = fun _ => 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      change U.test R.space (R.space.conj g δ) * (ω g : ℂ) * twistedWeight Φ a (height g) = 0
      rw [htest, Set.indicator_of_notMem (hmiss g), zero_mul, zero_mul]
  change R.J R.measure.μ (R.coset.indicator fun _ => 1) γ = 0
  rw [← htest, (hJ _ hlc hcs).2, hz, integral_zero, mul_zero]

namespace InducedRegular

variable (P : InducedRegular.{u,v,w,t,e,l} F) (j : P.L.rows.regular)

def transferTerm (r : P.Rep j) : ℂ :=
  (P.sums j).factor r * (P.sums j).integral r /
    (((P.sums j).connected r).relIndex (P.R.space.centralizer ((P.sums j).δ r)) : ℂ)

def OffUnit (n : P.Y) : Prop :=
  ∃ T : OrbitalTopology (P.aux n).ordinary, ∀ c,
    (P.aux n).atCenter c (P.B.eval j.val) ∈ offUnitSpan.{u,v,t,e,l} F (P.aux n).ordinary T

/-- Support exclusion before transfer and before averaging over the
auxiliary centers. -/
def Excluded : Prop :=
  (∀ r g, P.R.space.conj g ((P.sums j).δ r) ∉ P.R.coset) ∧
  ∀ n, P.OffUnit j n

theorem offUnit_zero (h : P.Comparison) (n : P.Y) (hx : P.OffUnit j n) : P.raw j n = 0 := by
  obtain ⟨T, hT⟩ := hx
  obtain ⟨V, _, _, he⟩ := h.reduce j n
  rw [he]
  apply Finset.sum_eq_zero
  intro c _
  exact mul_eq_zero_of_right _ (LinearMap.mem_ker.mp
    (offUnitSpan_le_ker.{u,v,t,e,l} F _ T (hT c)))

theorem endoscopic_zero_of_raw (hraw : ∀ n, P.raw j n = 0) :
    (P.sums j).endoscopic = 0 := by
  apply Finset.sum_eq_zero
  intro q _
  rw [P.stable j q, P.tower.stable_zero _ hraw, mul_zero]

theorem excluded_zero (h : P.Comparison) (hx : P.Excluded j) :
    (P.sums j).endoscopic = 0 ∧ (P.sums j).transferred = 0 := by
  constructor
  · exact P.endoscopic_zero_of_raw j (fun n => P.offUnit_zero j h n (hx.2 n))
  · apply Finset.sum_eq_zero
    intro r _
    have hz := LinearMap.mem_ker.mp (offUnitSpan_le_ker.{u,v,t,e,l} F P.R P.top
      (Submodule.subset_span ⟨_, _, _, P.integrals j r, hx.1 r⟩))
    rw [← h.integral j r, hz, mul_zero, zero_div]

/-- A finite auxiliary average as a sum of ordinary Lie rows. -/
def CenterExpansion (n : P.Y) {ι : Type z} [Fintype ι]
    (W : ι → LieDescentRow.{t,a,b,i,j,k} F) : Prop :=
  ∃ V : Finset (P.aux n).C,
    (P.aux n).DisjointCells V ∧ (P.aux n).Resolves V (P.B.eval j.val) ∧
    P.raw j n = ∑ c ∈ V, (↑((P.aux n).χ c) : ℂ)⁻¹ *
      (P.aux n).ordinary.r ((P.aux n).atCenter c (P.B.eval j.val)) ∧
    LieDescentRow.Groups W (fun c : V => (↑((P.aux n).χ c.val) : ℂ)⁻¹ *
      (P.aux n).ordinary.r ((P.aux n).atCenter c.val (P.B.eval j.val)))

theorem raw_eq (n : P.Y) {ι : Type z} [Fintype ι]
    {W : ι → LieDescentRow.{t,a,b,i,j,k} F} (h : P.CenterExpansion j n W) :
    P.raw j n = ∑ d, (W d).value := by
  obtain ⟨V, _, _, he, hg⟩ := h
  rw [he, ← LieDescentRow.sum_eq W hg]
  exact (Finset.sum_attach V _).symm

/-- The ramified cancellation alternative of §5.4(i). A node can also
vanish because every contributing auxiliary class misses its unit. -/
def Cancelled : Prop :=
  (∃ (ι : Type z) (_ : Fintype ι) (W : ι → LieDescentRow.{t,a,b,i,j,k} F),
    LieDescentRow.Groups W (P.transferTerm j) ∧ ∀ d, (W d).Cancels) ∧
  ∀ n, P.OffUnit j n ∨
    ∃ (ι : Type z) (_ : Fintype ι) (W : ι → LieDescentRow.{t,a,b,i,j,k} F),
      P.CenterExpansion j n W ∧ ∀ d, (W d).Cancels

theorem cancelled_zero (h : P.Comparison) (hx : P.Cancelled.{u,v,w,t,e,l,a,b,i,j,k,z} j) :
    (P.sums j).endoscopic = 0 ∧ (P.sums j).transferred = 0 := by
  constructor
  · apply P.endoscopic_zero_of_raw
    intro n
    rcases hx.2 n with ho | ⟨ι, fi, W, he, hc⟩
    · exact P.offUnit_zero j h n ho
    rw [P.raw_eq j n he]
    exact Finset.sum_eq_zero fun d _ => (W d).value_zero (hc d)
  · obtain ⟨ι, fi, W, he, hc⟩ := hx.1
    exact (LieDescentRow.sum_eq W he).trans (Finset.sum_eq_zero fun d _ =>
      (W d).value_zero (hc d))

end InducedRegular
end Langlands.Endoscopy.Weighted.Unramified
