import Langlands.Endoscopy.MW.MatrixCocycles
import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup

/-! # Finitely many real cocycle classes via polar decomposition -/

noncomputable section

open Matrix Filter Topology Langlands.LinearLieGroup
open Langlands.Group.AlgebraicMatrixPowers Langlands.Group.AlgebraicPolar
open Langlands.Group.FormSelfAdjointMean Langlands.Group.InternalPolarFactors
open Langlands.Group.MatrixPolarCompact
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Langlands.Endoscopy.MW

section Polar

variable {n : ℕ} {H : Subgroup (GL (Fin n) ℂ)}

private theorem pos_sq_unique {a b : GL (Fin n) ℂ}
    (ha : a.val.PosDef) (hb : b.val.PosDef) (h : a * a = b * b) : a = b := by
  apply Units.ext
  apply (CFC.sq_eq_sq_iff a.val b.val ha.posSemidef.nonneg hb.posSemidef.nonneg).mp
  simpa only [pow_two, Units.val_mul] using congrArg Units.val h

private theorem pos_unitary_conj_inv {a u : GL (Fin n) ℂ}
    (hu : star u = u⁻¹) (ha : a.val.PosDef) : (u * a⁻¹ * u⁻¹).val.PosDef := by
  have e := (posDef_inv ha).conjTranspose_mul_mul_same (B := (u⁻¹).val)
    (Matrix.mulVec_injective_iff_isUnit.mpr (u⁻¹).isUnit)
  rw [← Matrix.star_eq_conjTranspose, ← Units.coe_star, star_inv, hu, inv_inv] at e
  exact e

private theorem polar_conj {u p : GL (Fin n) ℂ} (hu : star u = u⁻¹)
    (hp : p.val.PosDef) (hg : conjGL (u * p) = (u * p)⁻¹) :
    conjGL p = u * p⁻¹ * u⁻¹ := by
  have e : star (u * p) * (u * p) = p * p := by
    rw [star_mul, star_eq_self_of_posDef hp, hu]
    group
  apply pos_sq_unique (posDef_conjGL hp) (pos_unitary_conj_inv hu hp)
  rw [← map_mul, ← e, map_mul, conjGL_star, hg, star_inv, star_mul,
    star_eq_self_of_posDef hp, hu]
  group

private theorem twist_unitary (hpoly : IsPolynomiallyDefined H)
    (had : ∀ g ∈ H, star g ∈ H) (hσ : ∀ g ∈ H, conjGL g ∈ H)
    (g : GL (Fin n) ℂ) (hmem : g ∈ H) (hg : conjGL g = g⁻¹) :
    ∃ b ∈ H, ∃ u ∈ H, u.val ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      conjGL u = u⁻¹ ∧ b * g * (conjGL b)⁻¹ = u := by
  obtain ⟨u, p, huH, hpH, hu, hp, rfl⟩ :=
    exists_unitary_posDef_factors H hpoly had g hmem
  have hu' : star u = u⁻¹ := by
    have hu'' : u ∈ unitary (GL (Fin n) ℂ) := by rw [Units.unitary_eq]; exact hu
    exact eq_inv_iff_mul_eq_one.mpr hu''.1
  have he := polar_conj hu' hp hg
  have hcu : conjGL u = u⁻¹ := by
    rw [map_mul, he] at hg
    apply mul_right_cancel (b := u * p⁻¹ * u⁻¹)
    rw [hg]
    group
  obtain ⟨w, hwH, hw, hww⟩ := exists_positive_sqrt H hpoly p hp hpH
  have hcw : conjGL w = u * w⁻¹ * u⁻¹ := by
    apply pos_sq_unique (posDef_conjGL hw) (pos_unitary_conj_inv hu' hw)
    rw [← map_mul, hww, he, ← hww]
    group
  refine ⟨conjGL w, hσ _ hwH, u, huH, hu, hcu, ?_⟩
  rw [conjGL_conjGL, hcw, ← hww]
  group

end Polar

/-- The square map has a local inverse fixing the identity in a closed linear group. -/
private theorem local_root {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [FiniteDimensional ℝ A] (G : Subgroup Aˣ)
    (hc : IsClosed (G : Set Aˣ)) :
    ∃ r : G → G, Tendsto r (𝓝 1) (𝓝 1) ∧ (∀ᶠ z in 𝓝 (1 : G), r z * r z = z) ∧
      ∀ᶠ t in 𝓝 (1 : G), r (t * t) = t := by
  let h := isExpLieAlgebra_of_isClosed G hc
  let c := h.chart 1
  have hcs : (1 : G) ∈ c.source := by
    show (((1⁻¹ * 1 : G) : Aˣ) : A) ∈ h.nhdOne
    simpa using h.one_mem_nhdOne
  have hc0 : c 1 = 0 := h.chart_self 1
  have hct : (0 : lieSubmodule G hc) ∈ c.target := hc0 ▸ c.map_source hcs
  have ht : Tendsto c (𝓝 1) (𝓝 0) := hc0 ▸ c.continuousAt hcs
  have hleft : ∀ᶠ z in 𝓝 (1 : G), h.expG (c z) = z := by
    filter_upwards [c.open_source.mem_nhds hcs] with z hz
    have hz' : 1 * h.expG (c z) = z := c.left_inv hz
    exact (one_mul _).symm.trans hz'
  have hs (X : lieSubmodule G hc) : h.expG X * h.expG X = h.expG ((2 : ℝ) • X) := by
    simpa only [one_smul, one_add_one_eq_two] using (h.expG_add_smul X 1 1).symm
  refine ⟨fun z => h.expG ((2⁻¹ : ℝ) • c z), ?_, ?_, ?_⟩
  · have he : h.expG 0 = 1 := hc0 ▸ hleft.self_of_nhds
    have hh := (h.continuous_expG.tendsto _).comp (ht.const_smul (2⁻¹ : ℝ))
    simpa only [smul_zero, he, Function.comp_def] using hh
  · filter_upwards [hleft] with z hz
    rw [hs, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, hz]
  · have hd : Tendsto (fun z => (2 : ℝ) • c z) (𝓝 1) (𝓝 0) := by
      simpa only [smul_zero] using ht.const_smul (2 : ℝ)
    filter_upwards [hleft, hd.eventually (c.open_target.eventually_mem hct)] with t ht' hmem
    have e : c (1 * h.expG ((2 : ℝ) • c t)) = (2 : ℝ) • c t := c.right_inv hmem
    rw [one_mul, ← hs, ht'] at e
    rw [e, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, ht']

private theorem equivalent_nearby {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (σ : G →* G) (hσ : Continuous σ)
    (r : G → G) (hr : Tendsto r (𝓝 1) (𝓝 1))
    (hr₂ : ∀ᶠ z in 𝓝 (1 : G), r z * r z = z)
    (h₂r : ∀ᶠ t in 𝓝 (1 : G), r (t * t) = t)
    (x : G) (hx : σ x = x⁻¹) :
    ∀ᶠ y in 𝓝 x, σ y = y⁻¹ → ∃ b : G, b * y * (σ b)⁻¹ = x := by
  have hz : Tendsto (fun y => y * x⁻¹) (𝓝 x) (𝓝 1) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).mul (tendsto_const_nhds (x := x⁻¹)))
  have ht : Tendsto (fun y => r (y * x⁻¹)) (𝓝 x) (𝓝 1) := hr.comp hz
  have hi : Tendsto (fun y => (r (y * x⁻¹))⁻¹) (𝓝 x) (𝓝 1) := by simpa using ht.inv
  have hτ : Tendsto (fun y => x * σ (r (y * x⁻¹)) * x⁻¹) (𝓝 x) (𝓝 1) := by
    simpa only [map_one, mul_one, mul_inv_cancel, Function.comp_def] using
      (tendsto_const_nhds (x := x) |>.mul ((hσ.tendsto _).comp ht) |>.mul
        (tendsto_const_nhds (x := x⁻¹)))
  filter_upwards [hz.eventually hr₂, hi.eventually h₂r, hτ.eventually h₂r] with y hy hyi hyτ
  intro hcy
  let t := r (y * x⁻¹)
  have htt : t * t = y * x⁻¹ := hy
  have he : x * σ t * x⁻¹ = t⁻¹ := by
    apply Eq.trans hyτ.symm
    refine Eq.trans (congrArg r ?_) hyi
    change x * σ t * x⁻¹ * (x * σ t * x⁻¹) = t⁻¹ * t⁻¹
    calc
      _ = x * σ (t * t) * x⁻¹ := by rw [map_mul]; group
      _ = (t * t)⁻¹ := by rw [htt, map_mul, map_inv, hx, hcy]; group
      _ = _ := by rw [_root_.mul_inv_rev]
  refine ⟨t⁻¹, ?_⟩
  have ey : y = t * t * x := by rw [htt]; group
  have ex : σ t = x⁻¹ * t⁻¹ * x := by rw [← he]; group
  rw [map_inv, inv_inv, ex, ey]
  group

private theorem continuous_conjGL {n : ℕ} :
    Continuous (conjGL : GL (Fin n) ℂ → GL (Fin n) ℂ) := by
  have hval : Continuous (fun g : GL (Fin n) ℂ => (conjGL g).val) := by
    refine continuous_matrix fun i j => ?_
    exact (Units.continuous_val.matrix_elem i j).star
  apply Units.continuous_iff.mpr
  refine ⟨hval, ?_⟩
  simpa only [Function.comp_def, map_inv] using hval.comp continuous_inv

/-- Finiteness of real cocycle classes in the given matrix realization. -/
theorem matrixCocyclesFinite : MatrixCocyclesFiniteStatement := by
  intro n H hc hpoly had hσ
  let σ : H →* H := (conjGL.comp H.subtype).codRestrict H fun g => hσ g g.property
  have hcont : Continuous σ :=
    (continuous_conjGL.comp continuous_subtype_val).subtype_mk _
  let K := (unitarySubgroup H.subtype : Set H) ∩ {u : H | σ u = u⁻¹}
  have hK : IsCompact K :=
    (isCompact_unitarySubgroup H.subtype hc.isClosedEmbedding_subtypeVal).inter_right
      (isClosed_eq hcont continuous_inv)
  obtain ⟨r, hr, hr₂, h₂r⟩ := local_root H hc
  let U (x : H) := {y : H | σ y = y⁻¹ → ∃ b : H, b * y * (σ b)⁻¹ = x}
  obtain ⟨S, hS, hcov⟩ := hK.elim_nhds_subcover U fun x hx =>
    equivalent_nearby σ hcont r hr hr₂ h₂r x hx.2
  refine ⟨Subtype.val '' (S : Set H), S.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.property, congrArg Subtype.val (hS x hx).2⟩
  intro g hmem hg
  obtain ⟨a, ha, u, hu, hunit, hcu, hau⟩ := twist_unitary hpoly had hσ g hmem hg
  let v : H := ⟨u, hu⟩
  have hv : σ v = v⁻¹ := Subtype.ext hcu
  have hvK : v ∈ K := ⟨(mem_unitarySubgroup H.subtype v).2 hunit, hv⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hcov hvK)
  obtain ⟨hxs, hvx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨b, hb⟩ := hvx hv
  refine ⟨b.val * a, H.mul_mem b.property ha, x, hxs, ?_⟩
  have eq : b.val * u * (conjGL b.val)⁻¹ = x.val := congrArg Subtype.val hb
  rw [← eq, ← hau, map_mul]
  group

end Langlands.Endoscopy.MW
