import Langlands.Stabilization.Ordinary.Spectral.HeightDerivative
import Langlands.Stabilization.Local.EndoscopicTheta

/-! # Propagation of rapid decay through the theta recursions -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

open Classical MeasureTheory Langlands.Stabilization.Local
open Langlands.Stabilization.Local.Spectral Langlands.Stabilization.Local.Schwartz
open Langlands.Endoscopy.SimultaneousTransfer CompactSystem

namespace Langlands.Stabilization.Ordinary.Spectral

universe z u v w r k t

section Subspace

variable {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
  {H : Type*} [AddCommGroup H] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {D : HeightChart G H} {J : Type*} (O : OrbitalChart D J)
  (e : Λ ≃+ H) (χ : Set (O.compact.Q →ₗ[ℂ] ℂ))

/-- Classes with rapidly decreasing coefficients after the given identification
of lattice and chart heights. -/
def heightClasses : Submodule ℂ O.almost.Q where
  carrier := {q | ∀ T ∈ χ, RapidlyDecreasing (Λ := Λ) (fun x => T (O.component (e x) q))}
  zero_mem' := by
    intro T _ l n
    exact ⟨0, fun x => by simp⟩
  add_mem' := by
    intro p q hp hq T ht l n
    obtain ⟨a, ha⟩ := hp T ht l n
    obtain ⟨b, hb⟩ := hq T ht l n
    refine ⟨a + b, fun x => ?_⟩
    simp only [map_add]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (abs_nonneg _) _)).trans
    rw [mul_add]
    exact add_le_add (ha x) (hb x)
  smul_mem' := by
    intro c p hp T ht l n
    obtain ⟨a, ha⟩ := hp T ht l n
    refine ⟨‖c‖ * a, fun x => ?_⟩
    simp only [map_smul, norm_smul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ha x) (norm_nonneg _)

theorem weighted_mem_heightClasses (hΛ : FullLattice Λ)
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    {κ : Type z} (coroot : κ → V) (p : O.almost.Q)
    (hp : ∀ T ∈ χ, IsWeightedFourier σ coroot (fun x => T (O.component (e x) p))) :
    p ∈ heightClasses O e χ :=
  fun T ht => rapid_weightedFourier σ hΛ (hp T ht)

theorem mem_heightClasses_iff {D' : HeightChart G Λ} (O' : OrbitalChart D' J)
    (χ' : Set (O'.compact.Q →ₗ[ℂ] ℂ)) (q : O'.almost.Q) :
    q ∈ heightClasses O' (AddEquiv.refl Λ) χ' ↔ IsSchwartzClass O' χ' q := Iff.rfl

theorem compact_mem_heightClasses (p : O.compact.Q) :
    O.ofCompact p ∈ heightClasses O e χ := by
  obtain ⟨f, rfl⟩ := O.compact.kernel.mkQ_surjective p
  let : TopologicalSpace H := ⊥
  let : DiscreteTopology H := ⟨rfl⟩
  have hl : IsLocallyConstant D.height := D.loc.comp (D.origin + ·)
  have hc : HasCompactSupport (f.val : G → ℂ) := f.property.2
  have hs := (hc.isCompact.image hl.continuous).finite_of_discrete
  intro T _ l n
  let b := fun x : Λ => |l x| ^ n * ‖T (O.component (e x) (O.ofCompact (O.compact.kernel.mkQ f)))‖
  obtain ⟨a, ha⟩ := ((hs.image e.symm).image b).bddAbove
  refine ⟨max a 0, fun x => ?_⟩
  by_cases hx : e x ∈ D.height '' tsupport f.val
  · exact (ha (Set.mem_image_of_mem b ⟨e x, hx, e.symm_apply_apply x⟩)).trans (le_max_left _ _)
  have hz : D.slice (e x) (D.includeTest f) = 0 := by
    apply Subtype.ext
    funext g
    change HeightChart.point (e x) (D.height g) * f.val g = 0
    by_cases hg : f.val g = 0
    · rw [hg, mul_zero]
    have hne : D.height g ≠ e x := fun h => hx ⟨g, subset_tsupport f.val hg, h⟩
    simp [HeightChart.point, hne]
  change |l x| ^ n * ‖T (O.compact.kernel.mkQ (D.slice (e x) (D.includeTest f)))‖ ≤ _
  rw [hz, map_zero, map_zero, norm_zero, mul_zero]
  exact le_max_right _ _

end Subspace

section Rows

variable {ι : Type w} {A B : ι → Tests.{u,v}} {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
  (U : Submodule ℂ Y)

theorem compactTheta_mem [PartialOrder ι] [Fintype ι]
    (C : CompactSystem A) (φ : ∀ i, (A i).Test →ₗ[ℂ] Y)
    (hφ : ∀ i f, φ i f ∈ U) (i : ι) (x : (A i).Q) : C.compactTheta φ i x ∈ U := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    unfold CompactSystem.compactTheta
    rw [WellFounded.fix_eq]
    simp only [CompactSystem.step, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sum_apply]
    refine U.sub_mem (hφ _ _) (U.sum_mem fun j _ => ?_)
    split
    · exact ih j ‹j < i› _
    · exact U.zero_mem

variable {W : Type k} [Group W] [TopologicalSpace W] (S : StableSystem.{u,v,w,r,k} A B W)
  (base : Row A Y)

theorem subtract_mem (hb : ∀ i x, base i x ∈ U) (i : ι) (x : (A i).Q) :
    S.subtract base i x ∈ U := by
  induction i using (measure S.dim).wf.induction with
  | h i ih =>
    unfold StableSystem.subtract
    rw [WellFounded.fix_eq]
    simp only [StableSystem.step, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    refine U.sub_mem (hb _ _) (U.sum_mem fun s _ => U.smul_mem _ ?_)
    exact ih _ (S.smaller i s) _

theorem stable_mem (hb : ∀ i x, base i x ∈ U) (i : ι) (x : (B i).Q) :
    S.stable base i x ∈ U := subtract_mem U S base hb i (S.lift i x)

theorem principal_mem (hb : ∀ i x, base i x ∈ U) (i : ι) (x : (A i).Q) :
    EndoscopicFamily.principal S base i x ∈ U := by
  simp only [EndoscopicFamily.principal, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply]
  exact U.add_mem (subtract_mem U S base hb i x)
    (U.sum_mem fun _ _ => U.smul_mem _ (stable_mem U S base hb _ _))

theorem theta_mem (hb : ∀ i x, base i x ∈ U) {C : Tests.{u,v}}
    (P : EndoscopicFamily.{u,v,w,k,t} C B W) (x : C.Q) : P.theta S base x ∈ U := by
  simp only [EndoscopicFamily.theta, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  exact U.sum_mem fun _ _ => U.smul_mem _ (stable_mem U S base hb _ _)

end Rows

section Projection

variable {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
  {H : Type*} [AddCommGroup H] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {D : HeightChart G H} {J : Type*} (O : OrbitalChart D J)
  (e : Λ ≃+ H) (χ : Set (O.compact.Q →ₗ[ℂ] ℂ))
  {ι : Type w} [PartialOrder ι] [Fintype ι] {A B : ι → Tests.{u,v}}
  {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
  (C : CompactSystem A) (φ : ∀ i, (A i).Test →ₗ[ℂ] Y) (p : Y →ₗ[ℂ] O.almost.Q)
  (hΛ : FullLattice Λ) (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
  {κ : Type z} (coroot : κ → V)
  (hφ : ∀ i f, ∀ T ∈ χ, IsWeightedFourier σ coroot (fun x => T (O.component (e x) (p (φ i f)))))

include hΛ hφ

theorem compactTheta_height (i : ι) (x : (A i).Q) :
    p (C.compactTheta φ i x) ∈ heightClasses O e χ :=
  compactTheta_mem ((heightClasses O e χ).comap p) C φ
    (fun j f => weighted_mem_heightClasses O e χ hΛ σ coroot _ (hφ j f)) i x

variable {W : Type k} [Group W] [TopologicalSpace W] (S : StableSystem.{u,v,w,r,k} A B W)

theorem stableTheta_height (i : ι) (x : (A i).Q) :
    S.stableTheta p (C.compactTheta φ) i x ∈ heightClasses O e χ :=
  subtract_mem (heightClasses O e χ) S (fun j => p.comp (C.compactTheta φ j))
    (compactTheta_height O e χ C φ p hΛ σ coroot hφ) i x

theorem endoscopicTheta_height {B' : Tests.{u,v}}
    (P : EndoscopicFamily.{u,v,w,k,t} B' B W) (x : B'.Q) :
    P.theta S (fun i => p.comp (C.compactTheta φ i)) x ∈ heightClasses O e χ :=
  theta_mem (heightClasses O e χ) S (fun j => p.comp (C.compactTheta φ j))
    (compactTheta_height O e χ C φ p hΛ σ coroot hφ) P x

end Projection

end Langlands.Stabilization.Ordinary.Spectral
