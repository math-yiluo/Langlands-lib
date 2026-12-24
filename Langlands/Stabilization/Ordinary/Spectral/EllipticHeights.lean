import Langlands.Stabilization.Ordinary.Spectral.ThetaSchwartz
import Langlands.Stabilization.Local.EpsilonSchwartz
import Langlands.Stabilization.Local.EndoscopicAssembly

/-! # Elliptic transfer of height estimates through the assembly equation -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

open Classical Langlands.Stabilization.Local
open Langlands.Stabilization.Local.Schwartz Langlands.Stabilization.Local.EpsilonSchwartz
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Ordinary.Spectral

universe z m n t r

variable {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

theorem rapid_restrict_height {Γ : AddSubgroup V} {a : Λ → ℂ} {b : Γ → ℂ}
    (hb : RapidlyDecreasing b)
    (h : ∀ x : Λ, ∀ y : Γ, (x : V) = y → a x = b y)
    (h0 : ∀ x : Λ, (x : V) ∉ Γ → a x = 0) :
    RapidlyDecreasing a := by
  intro l k
  obtain ⟨B, hB⟩ := hb l k
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : (x : V) ∈ Γ
  · rw [h x ⟨x, hx⟩ rfl]
    exact (hB ⟨x, hx⟩).trans (le_max_left _ _)
  · rw [h0 x hx, norm_zero, mul_zero]
    exact le_max_right _ _

theorem rapid_sum_height {ι : Type*} [Fintype ι] {f : ι → Λ → ℂ}
    (hf : ∀ i, RapidlyDecreasing (f i)) :
    RapidlyDecreasing (Λ := Λ) (fun x => ∑ i, f i x) := by
  intro l k
  choose C hC using fun i => hf i l k
  refine ⟨∑ i, C i, fun x => ?_⟩
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (abs_nonneg _) _)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hC i x

variable {G : Type m} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {D : HeightChart G Λ} {J : Type n} {O : OrbitalChart D J}
  {Δ : Diagram.{m,n,t}} [Fintype Δ.E] (P : TransferChart.{m,z,n,t,r} (leviChart O) Δ)

/-- Sum of the pullbacks of a family of elliptic linear functionals. -/
def ellipticPullback :
    (∀ d, (Δ.stable (Δ.top d)).Q →ₗ[ℂ] ℂ) →ₗ[ℂ] (O.compact.Q →ₗ[ℂ] ℂ) where
  toFun L := ∑ d, (L d).comp ((LinearMap.proj d).comp (P.T.comp P.coord.toLinearMap))
  map_add' L R := by
    ext x
    simp [Finset.sum_add_distrib]
  map_smul' c L := by
    ext x
    simp [Finset.mul_sum]

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
  {Φ : X →ₗ[ℂ] (Λ → Δ.Extended)} {θ : X →ₗ[ℂ] O.almost.Q}
  (hP : P.Realizes Φ θ)

include hP

theorem ellipticPullback_component (L : ∀ d, (Δ.stable (Δ.top d)).Q →ₗ[ℂ] ℂ)
    (f : X) (y : Λ) :
    classCoefficient O (ellipticPullback P L) (θ f) y =
      ∑ d, L d (Φ f y (Δ.top d)) := by
  simp only [classCoefficient, ellipticPullback, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact congrArg (L d) (hP f y d)

theorem ellipticPullback_rapid (L : ∀ d, (Δ.stable (Δ.top d)).Q →ₗ[ℂ] ℂ) (f : X)
    (Γ : Δ.E → AddSubgroup V) (b : ∀ d, Γ d → ℂ)
    (hb : ∀ d, RapidlyDecreasing (b d))
    (he : ∀ d (x : Λ) (y : Γ d), (x : V) = y → L d (Φ f x (Δ.top d)) = b d y)
    (h0 : ∀ d (x : Λ), (x : V) ∉ Γ d → L d (Φ f x (Δ.top d)) = 0) :
    RapidlyDecreasing (classCoefficient O (ellipticPullback P L) (θ f)) := by
  rw [funext (ellipticPullback_component P hP L f)]
  exact rapid_sum_height (f := fun d x => L d (Φ f x (Δ.top d))) fun d =>
    rapid_restrict_height (hb d) (he d) (h0 d)

theorem schwartz_of_assembly (χ : Set (O.compact.Q →ₗ[ℂ] ℂ)) (f : X)
    (Γ : Δ.E → AddSubgroup V) (b : ∀ d, Γ d → (Δ.stable (Δ.top d)).Q)
    (he : ∀ d (x : Λ) (y : Γ d), (x : V) = y → Φ f x (Δ.top d) = b d y)
    (h0 : ∀ d (x : Λ), (x : V) ∉ Γ d → Φ f x (Δ.top d) = 0)
    (hχ : ∀ T ∈ χ, ∃ L, ellipticPullback P L = T ∧
      ∀ d, RapidlyDecreasing (Λ := Γ d) (fun y => L d (b d y))) :
    IsSchwartzClass O χ (θ f) := by
  intro T ht
  obtain ⟨L, rfl, hL⟩ := hχ T ht
  exact ellipticPullback_rapid P hP L f Γ (fun d y => L d (b d y)) hL
    (fun d x y h => congrArg (L d) (he d x y h))
    (fun d x h => by rw [h0 d x h, map_zero])

theorem schwartz_of_auxiliary (χ : Set (O.compact.Q →ₗ[ℂ] ℂ)) (f : X)
    (Γ : Δ.E → AddSubgroup V) (N : Δ.E → LeviChart.{m,z,n})
    (e : ∀ d, Γ d ≃+ (N d).A)
    (p : ∀ d, (N d).orb.compact.Q →ₗ[ℂ] (Δ.stable (Δ.top d)).Q)
    (ψ : ∀ d, Set ((N d).orb.compact.Q →ₗ[ℂ] ℂ)) (a : ∀ d, (N d).orb.almost.Q)
    (ha : ∀ d, a d ∈ heightClasses (N d).orb (e d) (ψ d))
    (he : ∀ d (x : Λ) (y : Γ d), (x : V) = y →
      Φ f x (Δ.top d) = p d ((N d).orb.component (e d y) (a d)))
    (h0 : ∀ d (x : Λ), (x : V) ∉ Γ d → Φ f x (Δ.top d) = 0)
    (hχ : ∀ T ∈ χ, ∃ L, ellipticPullback P L = T ∧ ∀ d, (L d).comp (p d) ∈ ψ d) :
    IsSchwartzClass O χ (θ f) := by
  refine schwartz_of_assembly P hP χ f Γ
    (fun d y => p d ((N d).orb.component (e d y) (a d))) he h0 ?_
  intro T ht
  obtain ⟨L, hL, hψ⟩ := hχ T ht
  exact ⟨L, hL, fun d => ha d _ (hψ d)⟩

end Langlands.Stabilization.Ordinary.Spectral
