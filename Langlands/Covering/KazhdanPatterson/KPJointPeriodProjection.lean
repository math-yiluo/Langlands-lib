import Langlands.Covering.KazhdanPatterson.KPTraceQuotientMeasures
import Langlands.Analysis.Local.QuotientTopology
import Langlands.TraceFormula.TwistedKernelOperator

/-! # Projection of cutoff periods through a central extension -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported
namespace Langlands.KazhdanPatterson
open _root_.Topology
variable {G H : Type*} [Group G] [Group H] (p : G →* H) (Γ : Subgroup G) (Δ : Subgroup H)
    (hm : Γ.map p = Δ)
local notation "X" => LeftQuotient Γ
local notation "Y" => LeftQuotient Δ
local notation "i" => leftQuotientMap Γ
local notation "j" => leftQuotientMap Δ

/-- The map of rational quotients induced by a projection of ambient groups. -/
def kpPeriodProjection (h : Γ.map p = Δ) : X → Y :=
  Quotient.map p (fun x y hxy => QuotientGroup.rightRel_apply.mpr (by
    rw [← h, ← map_inv, ← map_mul]
    exact ⟨_, QuotientGroup.rightRel_apply.mp hxy, rfl⟩))
local notation "π" => kpPeriodProjection p Γ Δ hm

include hm in
theorem kpPeriodProjection.mk (x : G) : π (i x) = j (p x) := rfl

include hm in
private theorem lift_relation {x : G} {y : H} (h : j (p x) = j y) :
    ∃ γ : Γ, p (γ.val * x) = y := by
  have he : y * (p x)⁻¹ ∈ Γ.map p := hm.symm ▸ QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  obtain ⟨g,hg,hg'⟩ := he
  exact ⟨⟨g,hg⟩, by rw [map_mul, hg', inv_mul_cancel_right]⟩

section Central
variable (hs : Function.Surjective p) (hz : p.ker ≤ Subgroup.center G)
local notation "diag" => twistedKernelDiagonal Γ (MonoidHom.id G) (fun _ h => h)

include hm hs in
theorem kpPeriodProjection.surjective : Function.Surjective π := by
  rintro q
  obtain ⟨y,rfl⟩ := Quotient.exists_rep q
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨i x,rfl⟩

/-- The diagonal on the base, computed at any lift of a quotient point. -/
def kpProjectedDiagonal (h : Γ.map p = Δ) (s : Function.Surjective p) (f : G → ℂ) (q : Y) : ℂ :=
  diag f (Function.surjInv (kpPeriodProjection.surjective p Γ Δ h s) q)

include hm hz in
private theorem diagonal_eq (f : G → ℂ) {a b : X} (hab : π a = π b) : diag f a = diag f b := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  obtain ⟨γ,hγ⟩ := lift_relation p Γ Δ hm (x := x) (y := p y) hab
  let z := (γ.val * x)⁻¹ * y
  have hc : z ∈ Subgroup.center G := hz (by
    rw [MonoidHom.mem_ker, show z = (γ.val * x)⁻¹ * y from rfl, map_mul, map_inv, hγ, inv_mul_cancel])
  have hy : y = γ.val * (x * z) := by rw [← mul_assoc]; exact (mul_inv_cancel_left _ _).symm
  rw [hy, twistedKernelDiagonal_mk, twistedKernelDiagonal_mk,
    twistedKernel_left_mul_left _ _ _ γ, twistedKernel_left_mul_right _ _ _ (fun _ h => h) γ]
  apply tsum_congr
  intro g
  simp only [MonoidHom.id_apply, mul_inv_rev]
  simp only [mul_assoc]
  rw [← mul_assoc g.val x z, ← mul_assoc x⁻¹ (g.val * x) z, Subgroup.mem_center_iff.mp hc, inv_mul_cancel_left]

include hm hs hz in
theorem kpProjectedDiagonal.apply (f : G → ℂ) (x : X) :
    kpProjectedDiagonal p Γ Δ hm hs f (π x) = diag f x :=
  diagonal_eq p Γ Δ hm hz f (Function.surjInv_eq (kpPeriodProjection.surjective p Γ Δ hm hs) _)
end Central

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]
include hm in
theorem kpPeriodProjection.continuous (hp : Continuous p) : Continuous π := by
  rw [(leftQuotient_isOpenQuotientMap Γ).isQuotientMap.continuous_iff]
  exact (leftQuotient_isOpenQuotientMap Δ).continuous.comp hp

include hm in
theorem kpPeriodProjection.proper [LocallyCompactSpace H] (hp : IsProperMap p)
    (hΔ : IsClosed (Δ : Set H)) : IsProperMap π := by
  have := leftQuotient_t2Space Δ hΔ
  have := leftQuotient_locallyCompactSpace Δ
  refine isProperMap_iff_isCompact_preimage.mpr ⟨kpPeriodProjection.continuous p Γ Δ hm hp.continuous, ?_⟩
  intro B hB
  obtain ⟨A,hA,rfl⟩ := leftQuotient_exists_isCompact_image Δ hΔ hB
  have he : (π) ⁻¹' (j '' A) = i '' (p ⁻¹' A) := by
    ext q
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨γ,hγ⟩ := lift_relation p Γ Δ hm (x := x) (y := y) he.symm
      refine ⟨γ.val * x, show p _ ∈ A from hγ.symm ▸ hy, ?_⟩
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simp [γ.property]))
    · rintro ⟨y,hy,he⟩
      exact ⟨p y,hy,congrArg (π) he⟩
  rw [he]
  exact (hp.isCompact_preimage hA).image (leftQuotient_isOpenQuotientMap Γ).continuous

include hm in
theorem kpProjectedDiagonal.continuous [T2Space G] [LocallyCompactSpace G] [DiscreteTopology Γ]
    (hs : Function.Surjective p) (hz : p.ker ≤ Subgroup.center G) (hp : IsOpenQuotientMap p)
    (f : C_c(G, ℂ)) : Continuous (kpProjectedDiagonal p Γ Δ hm hs f) := by
  rw [(leftQuotient_isOpenQuotientMap Δ).isQuotientMap.continuous_iff,
    hp.isQuotientMap.continuous_iff]
  simp only [Function.comp_def, ← kpPeriodProjection.mk p Γ Δ hm,
    kpProjectedDiagonal.apply p Γ Δ hm hs hz]
  exact (continuous_uncurry_twistedKernel Γ (MonoidHom.id G) continuous_id f).comp
    (continuous_id.prodMk continuous_id)

end Langlands.KazhdanPatterson
