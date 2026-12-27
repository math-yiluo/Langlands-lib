import Langlands.Stabilization.Ordinary.Spectral.CentralHeightCut
import Langlands.Stabilization.Ordinary.Spectral.EpsilonHeights
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Elliptic transfer at projected central heights -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

open Langlands.Stabilization.Local Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Local.EpsilonSchwartz Langlands.Stabilization.Geometric
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Ordinary.Spectral

universe z m n t r w

variable {V : Type z} [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : AddSubgroup V}

/-- A central auxiliary chart with compact transfer to a stable test space.
Only coefficients on the given regular set are needed. -/
structure CentralAuxiliary (B : Tests.{m,n}) (regular : Set B.Index) (ht : B.Index → Λ) where
  M : Type m
  [group : Group M]
  [top : TopologicalSpace M]
  [topGroup : IsTopologicalGroup M]
  [haus : T2Space M]
  [lc : LocallyCompactSpace M]
  [td : TotallyDisconnectedSpace M]
  E : Type w
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  Γ : AddSubgroup E
  [discrete : DiscreteTopology Γ]
  D : HeightChart M Γ
  I : Type n
  O : OrbitalChart D I
  S : Set I
  Z : Subgroup M
  ζ : Z →* Circle
  A : AuxiliaryHeight (centralPeriods D Z) V
  rows : Matching (centralCompactTests O Z ζ S) B
  covers : regular ⊆ rows.regular
  height : ∀ (j : regular) (i : S), i ∈ (rows.coeff ⟨j.val, covers j.property⟩).support →
    A.proj (O.ht i.val) = (ht j.val : V)
  transfer : (centralCompactTests O Z ζ S).Q →ₗ[ℂ] B.Q
  matched : rows.IsTransfer transfer

attribute [instance] CentralAuxiliary.group CentralAuxiliary.top CentralAuxiliary.topGroup
  CentralAuxiliary.haus CentralAuxiliary.lc CentralAuxiliary.td CentralAuxiliary.norm
  CentralAuxiliary.space CentralAuxiliary.dim CentralAuxiliary.discrete

namespace CentralAuxiliary

variable {B : Tests.{m,n}} {regular : Set B.Index} {ht : B.Index → Λ}
  (N : CentralAuxiliary.{z,m,n,w} B regular ht)

abbrev Classes := (centralTests N.O N.Z N.ζ).Q

abbrev Forms := (centralCompactTests N.O N.Z N.ζ N.S).Q →ₗ[ℂ] ℂ

/-- The uncut matching row on almost compact central orbital classes. -/
def value (j : regular) : N.Classes →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun i : N.S => (centralTests N.O N.Z N.ζ).eval i.val)
    (N.rows.coeff ⟨j.val, N.covers j.property⟩)

/-- Compact stable transfer after cutting off at the projected height. -/
def component (y : Λ) : N.Classes →ₗ[ℂ] B.Q :=
  N.transfer.comp (projectedComponent N.O N.S N.A y)

theorem eval_component (y : Λ) (x : N.Classes) (j : regular) :
    B.eval j.val (N.component y x) = HeightChart.point y (ht j.val) * N.value j x := by
  rw [component, LinearMap.comp_apply, N.matched.eval_apply ⟨j.val, N.covers j.property⟩,
    value, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, eval_projectedComponent, N.height j i hi,
    smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hy : (ht j.val : V) = (y : V) ↔ ht j.val = y := Subtype.val_inj
  unfold HeightChart.point
  by_cases h : ht j.val = y
  · rw [ite_eq_left (hy.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hy.mp h), ite_eq_right h]

theorem decreasing_component [FiniteDimensional ℝ V] {ψ : Set N.Forms}
    {x : N.Classes} (hx : x ∈ centralHeightClasses N.O N.S ψ)
    {L : B.Q →ₗ[ℂ] ℂ} (hL : L.comp N.transfer ∈ ψ) :
    RapidlyDecreasing (Λ := Λ) (fun y => L (N.component y x)) :=
  decreasing_projectedComponent N.O N.S N.A Λ hx hL

end CentralAuxiliary

variable {G : Type m} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {D : HeightChart G Λ} {J : Type n} {O : OrbitalChart D J}
  {Δ : Diagram.{m,n,t}} (P : TransferChart.{m,z,n,t,r} (leviChart O) Δ)
  (N : ∀ d, CentralAuxiliary.{z,m,n,w} (Δ.stable (Δ.top d)) (P.rows d).regular (P.ht d))

/-- The ordinary transfer row evaluated on the almost compact output. -/
def ordinaryRow (d : Δ.E) (j : (P.rows d).regular) : O.almost.Q →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ O.almost.eval ((P.rows d).coeff j)

theorem eval_transfer_component (x : O.almost.Q) (d : Δ.E) (j : (P.rows d).regular)
    (y : Λ) :
    (Δ.stable (Δ.top d)).eval j.val (P.transfer x y d) =
      HeightChart.point y (P.ht d j.val) * ordinaryRow P d j x := by
  have h := (P.matched d).eval_apply j (O.component y x)
  refine h.trans ?_
  rw [ordinaryRow, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.smul_apply]
  change ((_ : ℂ) • O.compact.eval i (O.component y x)) = _
  rw [LinearMap.smul_apply, O.eval_component, P.height d j i hi, smul_eq_mul, smul_eq_mul,
    mul_left_comm]

variable {x : O.almost.Q} {a : ∀ d, (N d).Classes}
  (he : ∀ d j, ordinaryRow P d j x = (N d).value j (a d))

include he in
theorem transfer_central_component (d : Δ.E) (y : Λ) :
    P.transfer x y d = (N d).component y (a d) := by
  apply (P.determines d).eq_of_eval_eq
  intro j
  rw [eval_transfer_component, (N d).eval_component, he]

variable [Fintype Δ.E]

include he in
theorem elliptic_central_component (L : ∀ d, (Δ.stable (Δ.top d)).Q →ₗ[ℂ] ℂ) (y : Λ) :
    classCoefficient O (ellipticPullback P L) x y =
      ∑ d, L d ((N d).component y (a d)) := by
  simp only [classCoefficient, ellipticPullback, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact congrArg (L d) (transfer_central_component P N he d y)

include he in
theorem schwartz_of_central_auxiliary [FiniteDimensional ℝ V]
    (χ : Set (O.compact.Q →ₗ[ℂ] ℂ)) (ψ : ∀ d, Set (N d).Forms)
    (ha : ∀ d, a d ∈ centralHeightClasses (N d).O (N d).S (ψ d))
    (hχ : ∀ T ∈ χ, ∃ L, ellipticPullback P L = T ∧
      ∀ d, (L d).comp (N d).transfer ∈ ψ d) :
    IsSchwartzClass O χ x := by
  intro T ht
  obtain ⟨L, rfl, hL⟩ := hχ T ht
  rw [funext (elliptic_central_component P N he L)]
  exact rapid_sum_height (f := fun d y => L d ((N d).component y (a d)))
    fun d => (N d).decreasing_component (ha d) (hL d)

open Langlands.Stabilization.Local.Epsilon Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm

theorem schwartz_epsilon_of_central_auxiliary [FiniteDimensional ℝ V]
    {B : Tests.{m,n}} {Y : Type*} [TopologicalSpace Y] {p : J → Y}
    {Z : Type*} [TopologicalSpace Z] {q : B.Index → Z} {X : Set Z} {S : Set J}
    {I IE : Dist O.compact →ₗ[ℂ] Dist B} {R : Parameters (leviChart O) p}
    {θ θE : B.Q →ₗ[ℂ] O.almost.Q}
    (hε : Epsilon.Realizes (leviChart O) B p q X S I IE R (θ - θE)
      (epsilon (leviChart O) B q X S I IE))
    (f : tests00 B q X)
    (χ : Set (O.compact.Q →ₗ[ℂ] ℂ)) (ψ : ∀ d, Set (N d).Forms)
    (hθ : IsSchwartzClass O χ (θ f.val))
    (hrows : ∀ d j, ordinaryRow P d j (θE f.val) = (N d).value j (a d))
    (ha : ∀ d, a d ∈ centralHeightClasses (N d).O (N d).S (ψ d))
    (hχ : ∀ T ∈ χ, ∃ L, ellipticPullback P L = T ∧
      ∀ d, (L d).comp (N d).transfer ∈ ψ d) :
    IsSchwartzClass O χ (epsilon (leviChart O) B q X S I IE f) :=
  schwartz_epsilon O B q X S I IE R hε χ f hθ
    (schwartz_of_central_auxiliary P N hrows χ ψ ha hχ)

end Langlands.Stabilization.Ordinary.Spectral
