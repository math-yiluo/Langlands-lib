import Langlands.Stabilization.Geometric.UnipotentHeckeEvaluation
import Langlands.Analysis.CompactLinearIntegralJet

/-! # Smooth archimedean coordinates under weighted compact averages -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula Filter Topology MeasureTheory
open scoped ContDiff Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Stabilization.Geometric.GeometricTests

open Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group partTopology
  GlobalCentralTorus.domain_group

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {S : Finset (Place F)} {j : G.Indices S}
    {Y : Type v} [TopologicalSpace Y]

/-- Expand left and right translations simultaneously in all entries of
the same representation, with parameter-dependent coefficients. -/
theorem ArchEntry.translates {c : Z.domain S j → ℂ} (hc : ArchEntry c)
    {l r : Y → Z.domain S j} (hl : Continuous l) (hr : Continuous r) :
    ∃ (J : Type) (_ : Fintype J) (d : J → Z.domain S j → ℂ) (a : J → Y → ℂ),
      (∀ b, ArchEntry (d b)) ∧ (∀ b, Continuous (a b)) ∧
      ∀ y x, c (l y * x * r y) = ∑ b, a b y * d b x := by
  obtain ⟨w,hw,g,n,ρ,s,t,he⟩ := hc
  let v : S := ⟨Sum.inl w,hw⟩
  let A := (G.localGroup v.val).component (j v)
  let := A.reductive.isAffineHom
  let := AlgebraicGeometry.isAffine_of_isAffineHom A.G.X.hom
  let e := NumberField.InfinitePlace.Completion.extensionEmbedding w
  let m := fun (z : A.points) (s t : Fin n) => e ((ρ.rationalMatrix z).val s t)
  have hm (s t : Fin n) : Continuous (fun z => m z s t) :=
    (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
      (ρ.continuous_rationalMatrix_entry s t)
  have hv : Continuous (fun x : Z.domain S j => x.val v) :=
    (continuous_apply v).comp continuous_subtype_val
  refine ⟨Fin n × Fin n,inferInstance,fun b x => m (x.val v) b.2 b.1,
    fun b y => m (g * (l y).val v) s b.2 * m ((r y).val v) b.1 t,?_,?_,?_⟩
  · intro b
    refine ⟨w,hw,1,n,ρ,b.2,b.1,fun x => ?_⟩
    dsimp only
    rw [one_mul]
  · exact fun b => ((hm _ _).comp (continuous_const.mul (hv.comp hl))).mul
      ((hm _ _).comp (hv.comp hr))
  · intro y x
    rw [he, Fintype.sum_prod_type]
    change m (g * ((l y).val v * x.val v * (r y).val v)) s t = _
    simp only [m, ← mul_assoc, map_mul, Units.val_mul, Matrix.mul_apply, map_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

namespace ArchAverage

variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]

/-- Apply the rows of the coefficient matrix, and encode the weight on a
separate scalar coordinate. The latter will be evaluated at one. -/
def rows (a : ∀ i, J i → Y → ℂ) (b : Y → ℂ) (y : Y) :
    (((Σ i, J i) → ℂ) × ℂ) →L[ℝ] ((I → ℂ) × ℂ) :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun z => (fun i => ∑ t, a i t y * z.1 ⟨i,t⟩, b y * z.2)
    map_add' := by
      intro x z
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rfl
    map_smul' := by
      intro s z
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, mul_smul_comm,
        ← Finset.smul_sum]
      rfl } : (((Σ i, J i) → ℂ) × ℂ) →ₗ[ℝ] ((I → ℂ) × ℂ))

theorem continuous_rows {a : ∀ i, J i → Y → ℂ} (ha : ∀ i t, Continuous (a i t))
    {b : Y → ℂ} (hb : Continuous b) : Continuous (rows a b) := by
  apply continuous_clm_apply.mpr
  intro x
  exact (continuous_pi fun i => continuous_finsetSum _ fun t _ =>
    (ha i t).mul (continuous_const (y := x.1 ⟨i,t⟩))).prodMk (hb.mul continuous_const)

variable [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]

theorem smooth_rows {a : ∀ i, J i → Y → ℂ} (ha : ∀ i t, Continuous (a i t))
    {b : Y → ℂ} (hb : Continuous b) {φ : (I → ℂ) → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun z : (Σ i, J i) → ℂ => ∫ y, b y * φ (fun i => ∑ t, a i t y * z ⟨i,t⟩) ∂ν) := by
  let ψ := fun x : (I → ℂ) × ℂ => x.2 * φ x.1
  have hψ : ContDiff ℝ ∞ ψ := contDiff_snd.mul (hφ.comp contDiff_fst)
  have h := Analysis.contDiff_compactLinearIntegral ν (continuous_rows ha hb) hψ
  have he : ContDiff ℝ ∞ (fun z : (Σ i, J i) → ℂ => (z,(1 : ℂ))) :=
    contDiff_id.prodMk contDiff_const
  have hh := h.comp he
  change ContDiff ℝ ∞ (fun z : (Σ i, J i) → ℂ =>
    ∫ y, (b y * 1) * φ (fun i => ∑ t, a i t y * z ⟨i,t⟩) ∂ν) at hh
  simpa only [mul_one] using hh

theorem translate_chart {l r : Y → Z.domain S j} (hl : Continuous l) (hr : Continuous r)
    {b : Y → ℂ} (hb : Continuous b) {c : I → Z.domain S j → ℂ} (hc : ∀ i, ArchEntry (c i))
    {φ : (I → ℂ) → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ (J : Type) (_ : Fintype J) (d : J → Z.domain S j → ℂ) (ψ : (J → ℂ) → ℂ),
      (∀ i, ArchEntry (d i)) ∧ ContDiff ℝ ∞ ψ ∧
      ∀ x, (∫ y, b y * φ (fun i => c i (l y * x * r y)) ∂ν) = ψ (fun t => d t x) := by
  choose J hJ d a hd ha he using fun i => (hc i).translates hl hr
  let _ : ∀ i, Fintype (J i) := hJ
  refine ⟨Σ i, J i,inferInstance,fun t => d t.1 t.2,_,fun t => hd t.1 t.2,
    smooth_rows ν ha hb hφ,fun x => ?_⟩
  simp only [he]

end ArchAverage
end Langlands.Stabilization.Geometric.GeometricTests
