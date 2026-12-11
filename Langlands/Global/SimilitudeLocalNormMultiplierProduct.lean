import Langlands.Global.SimilitudeLocalExponentialProduct
import Langlands.Global.SimilitudeRationalNormMultiplier

/-! # The norm-multiplier projection in finite-place exponential coordinates -/

noncomputable section

open Function Metric Module Set Topology
open scoped Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

section SubmoduleBall

attribute [local instance] LieRing.ofAssociativeRing

variable {R A : Type*} [NontriviallyNormedField R] [NormedRing A] [NormedAlgebra R A]
  [IsUltrametricDist A] (σ : AlgebraInvolution R A)

/-- The intersection of an ambient subspace and a closed ball of the similitude Lie algebra. -/
def similitudeLieSubmoduleBall (P : Submodule R A) {r : ℝ} (hr : 0 < r) :
    AddSubgroup σ.similitudeLieAlgebra := by
  let L := σ.similitudeLieAlgebra
  let : IsUltrametricDist L := IsUltrametricDist.subtype (· ∈ L)
  exact P.toAddSubgroup.comap L.toSubmodule.subtype.toAddMonoidHom ⊓
    (IsUltrametricDist.closedBall_openAddSubgroup L hr).toAddSubgroup

theorem mem_similitudeLieSubmoduleBall {P : Submodule R A} {r : ℝ} (hr : 0 < r)
    {x : σ.similitudeLieAlgebra} :
    x ∈ σ.similitudeLieSubmoduleBall P hr ↔
      (x : A) ∈ P ∧ x ∈ closedBall (0 : σ.similitudeLieAlgebra) r := Iff.rfl

end SubmoduleBall

section FiniteChart

attribute [local instance] LieRing.ofAssociativeRing

variable {R A : Type*} [NontriviallyNormedField R] [NormedRing A] [NormedAlgebra R A]
  [IsUltrametricDist A] (σ : AlgebraInvolution R A) {Z S : Submodule R A}
  (l : (Z × S) ≃ₗ[R] σ.similitudeLieAlgebra)
  (hl : ∀ zx, (l zx : A) = (zx.1 : A) + (zx.2 : A))

local notation "L" => σ.similitudeLieAlgebra

include hl

/-- In the addition coordinates, the sum of the two subspace balls is their product. -/
theorem similitudeLieSubmoduleBall_add_eq {r : ℝ} (hr : 0 < r) :
    (↑(σ.similitudeLieSubmoduleBall S hr) : Set L) +
        (↑(σ.similitudeLieSubmoduleBall Z hr) : Set L) =
      l '' (closedBall (0 : Z) r ×ˢ closedBall (0 : S) r) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨huS, huD⟩ := (σ.mem_similitudeLieSubmoduleBall hr).mp hu
    obtain ⟨hvZ, hvD⟩ := (σ.mem_similitudeLieSubmoduleBall hr).mp hv
    let z : Z := ⟨(v : A), hvZ⟩
    let s : S := ⟨(u : A), huS⟩
    refine ⟨(z, s), ⟨hvD, huD⟩, Subtype.ext ?_⟩
    rw [hl]
    exact add_comm _ _
  · rintro ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
    refine Set.mem_add.mpr ⟨l (0, s), ?_, l (z, 0), ?_, ?_⟩
    · have h : (l (0, s) : A) = (s : A) := by simp [hl]
      refine (σ.mem_similitudeLieSubmoduleBall hr).mpr ⟨h.symm ▸ s.property, ?_⟩
      rw [mem_closedBall, dist_zero_right]
      change ‖(l (0, s) : A)‖ ≤ r
      rw [h]
      change ‖s‖ ≤ r
      simpa only [mem_closedBall, dist_zero_right] using hs
    · have h : (l (z, 0) : A) = (z : A) := by simp [hl]
      refine (σ.mem_similitudeLieSubmoduleBall hr).mpr ⟨h.symm ▸ z.property, ?_⟩
      rw [mem_closedBall, dist_zero_right]
      change ‖(l (z, 0) : A)‖ ≤ r
      rw [h]
      change ‖z‖ ≤ r
      simpa only [mem_closedBall, dist_zero_right] using hz
    · rw [← map_add]
      simp

variable [CharZero R] [CompleteSpace R] [CompleteSpace A] [FiniteDimensional R A] [Nontrivial A]
  {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)

local notation "D" => closedBall (0 : L) r

/-- The exponential of the sum of the special unitary and central Lie balls
is open and is their product. The former factor lies in the kernel and
the norm-multiplier projection is injective on the latter factor when the
kernel criterion holds throughout the Lie ball. -/
theorem similitudeLieChartImage_split {T : Type*} [Group T]
    (f : σ.similitudes →* T) (e : D ≃ₜ σ.normSimilitudeCongruence hr.le hr₁)
    (he : ∀ x, (σ.underlyingUnit (e x).val : A) = NormedSpace.exp ((x.val : L) : A))
    (hcentral : ∀ z ∈ Z, ∀ x : A, Commute z x)
    (hconv : closedBall (0 : A) r ⊆ eball 0 (NormedSpace.expSeries R A).radius)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ S) :
    let U : Set L := σ.similitudeLieSubmoduleBall S hr
    let C : Set L := σ.similitudeLieSubmoduleBall Z hr
    let E := σ.similitudeLieChartImage hr hr₁ e
    IsOpen (E (U + C)) ∧ E (U + C) = E U * E C ∧
      E U ⊆ (f.ker : Set σ.similitudes) ∧ InjOn f (E C) := by
  let U := σ.similitudeLieSubmoduleBall S hr
  let C := σ.similitudeLieSubmoduleBall Z hr
  let E := σ.similitudeLieChartImage hr hr₁ e
  have hU {x : L} (hx : x ∈ U) := (σ.mem_similitudeLieSubmoduleBall hr).mp hx
  have hC {x : L} (hx : x ∈ C) := (σ.mem_similitudeLieSubmoduleBall hr).mp hx
  let : IsUltrametricDist Z := IsUltrametricDist.subtype (· ∈ Z)
  let : IsUltrametricDist S := IsUltrametricDist.subtype (· ∈ S)
  refine ⟨σ.isOpen_similitudeLieChartImage hr hr₁ e ?_, ?_, ?_, ?_⟩
  · rw [σ.similitudeLieSubmoduleBall_add_eq l hl hr]
    exact l.toContinuousLinearEquiv.isOpenMap
      _ ((IsUltrametricDist.isOpen_closedBall 0 hr.ne').prod
        (IsUltrametricDist.isOpen_closedBall 0 hr.ne'))
  · exact σ.similitudeLieChartImage_add hr hr₁ e he
      (fun _ hx => (hU hx).2) (fun _ hx => (hC hx).2)
      (fun x _ y hy => (hcentral _ (hC hy).1 (x : A)).symm) hconv
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact MonoidHom.mem_ker.mpr ((hker x).mpr (hU hx).1)
  · refine σ.injOn_similitudeLieChartImage_of_trivial_ker hr hr₁ e he f C
      (fun _ hx => (hC hx).2)
      (fun x hx y _ => hcentral _ (hC hx).1 (y : A)) hconv ?_
    intro x hx hf
    let z : Z := ⟨x.val, (hC hx).1⟩
    let s : S := ⟨x.val, (hker x).mp hf⟩
    have h : l (z, 0) = l (0, s) := by
      apply Subtype.ext
      simp [hl, z, s]
    have hz : z = 0 := congrArg Prod.fst (l.injective h)
    exact Subtype.ext (congrArg (fun t : Z => (t : A)) hz)

end FiniteChart

section CommonCentralImage

open Langlands.CentralSimple.UnitaryPoints
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]
  (σ : AlgebraInvolution ℚ B) (R : Type) [Field R] [Algebra ℚ R]
  (a : Bˣ) (ha : σ (a : B) = a)

local notation "A" => R ⊗[ℚ] B
local notation "τ" => σ.hermitianTwist a ha

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
private theorem apply_baseChange_hermitianTwist (x : A) :
    (τ).baseChange R x =
      ((1 : R) ⊗ₜ[ℚ] (↑a⁻¹ : B)) * σ.baseChange R x * ((1 : R) ⊗ₜ[ℚ] (a : B)) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b =>
    simp only [baseChange_tmul, hermitianTwist_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
  | add x y hx hy =>
    simp only [AlgebraInvolution.apply_add, hx, hy, mul_add, add_mul]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original and twisted norm-multiplier maps agree on a common underlying unit
that commutes with the twisting element. -/
theorem rationalNormMultiplierMap_eq_twist_of_commute (hσ : σ.IsSecondKind)
    (g : (σ.baseChange R).similitudes) (g' : ((τ).baseChange R).similitudes)
    (hg : g.1.1 = g'.1.1)
    (hc : Commute (g.1.1 : A) ((1 : R) ⊗ₜ[ℚ] (a : B))) :
    σ.rationalNormMultiplierMap hσ R g = σ.rationalTwistNormMultiplierMap hσ R a ha g' := by
  have haR : σ.baseChange R ((1 : R) ⊗ₜ[ℚ] (a : B)) =
      (1 : R) ⊗ₜ[ℚ] (a : B) := by rw [baseChange_tmul, ha]
  have hcu := congrArg (σ.baseChange R) hc.eq
  rw [apply_mul, apply_mul, haR] at hcu
  have heq : (τ).baseChange R (g.1.1 : A) = σ.baseChange R (g.1.1 : A) := by
    rw [σ.apply_baseChange_hermitianTwist R a ha, mul_assoc, ← hcu, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, mul_one, ← Algebra.TensorProduct.one_def,
      one_mul]
  have hm : g.1.2 = g'.1.2 := by
    apply Units.ext
    apply (algebraMap R A).injective
    rw [← ((σ.baseChange R).mem_similitudes_iff g.1).mp g.2,
      ← (((τ).baseChange R).mem_similitudes_iff g'.1).mp g'.2, ← hg, heq]
  apply Subtype.ext
  apply Prod.ext
  · let : Algebra σ.rationalFixedCenter B := σ.rationalFixedCenterAlgebra
    let := σ.rationalFixedCenterRatTower
    let := σ.rationalFixedCenterTower
    exact congrArg (fun u : Aˣ =>
      relativeNorm σ.rationalFixedCenter (RationalCenter B) B _
        (Units.map (tensorEquiv ℚ σ.rationalFixedCenter B R).toRingHom.toMonoidHom u)) hg
  · exact hm

end CommonCentralImage

end Langlands.Shimura.AlgebraInvolution
