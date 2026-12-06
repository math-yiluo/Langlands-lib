import Langlands.Representation.Archimedean.CompactFiniteClosure
import Langlands.Representation.Archimedean.CompactSmoothFiniteDensity
import Langlands.Representation.Archimedean.LieGroupSmoothDensity
import Langlands.Representation.Unitary.CompactIsometricAverage
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Langlands.Shimura.Unitary.HarrisUnitaryCompactAdmissibility
import Langlands.Shimura.Unitary.HarrisUnitaryCompactAverage
import Langlands.Shimura.Unitary.HarrisUnitaryGeneration
import Langlands.Shimura.Unitary.HarrisUnitaryKFiniteIrreducibilityStatement
import Langlands.Shimura.Unitary.HarrisUnitaryLieModel

/-! # Irreducibility of the Harris compact-finite vectors -/

noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ComplexInnerProductSpace ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.FiniteVectors Langlands.LinearLieGroup

private theorem inner_orbit_derivatives {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : G →* (H →L[ℂ] H))
    (hinner : ∀ g v w, ⟪π g v, π g w⟫_ℂ = ⟪v, w⟫_ℂ)
    {c : ℝ → G} (hc : c 0 = 1) {v w a b : H}
    (hv : HasDerivAt (fun t => π (c t) v) a 0) (hw : HasDerivAt (fun t => π (c t) w) b 0) :
    ⟪a, w⟫_ℂ + ⟪v, b⟫_ℂ = 0 := by
  have hd := hv.inner ℂ hw
  rw [show (fun t => ⟪π (c t) v, π (c t) w⟫_ℂ) = fun _ => ⟪v, w⟫_ℂ from
    funext fun t => hinner (c t) v w] at hd
  simpa only [hc, map_one, one_apply_eq_self, add_comm] using
    hd.unique (hasDerivAt_const (0 : ℝ) ⟪v, w⟫_ℂ)

/-- The compact-finite part of an irreducible unitary representation of the Harris norm-one
group is irreducible for the compact group and the derivatives of the tangent curves. -/
theorem harrisUnitaryKFiniteIrreducibilityByProjection : HarrisUnitaryKFiniteIrreducibilityStatement := by
  intro n I _ _ d H _ _ _ π hinner hcont hirr W hW0 hWfinite hWK hWX x hx
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  by_cases hn : n = 0
  · subst n
    let L : Submodule ℂ H := ℂ ∙ w
    have hle : L ≤ W := (Submodule.span_singleton_le_iff_mem w W).mpr hw
    have hL0 : L ≠ ⊥ := fun hL => hw0 (Submodule.span_singleton_eq_bot.mp hL)
    have hg (g : HarrisUnitaryGroup 0 I d) : g = 1 :=
      Subtype.ext (Units.ext (Subsingleton.elim _ _))
    have hL := (hirr L L.closed_of_finiteDimensional (fun g z hz => by
      simpa only [hg g, map_one, one_apply_eq_self] using hz)).resolve_left hL0
    exact hle (hL ▸ Submodule.mem_top)
  let : Fintype I := Fintype.ofFinite I
  let G := HarrisUnitaryGroup n I d
  let K := harrisUnitaryCompact n I d
  have hK : K = harrisUnitaryK n I d := harrisUnitaryCompact_eq n I d
  rw [← hK] at hWfinite hWK hx
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : CompactSpace K := compactSpace_harrisUnitaryCompact n I d
  let μ : Measure K := Analysis.compactProbabilityHaar K
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup (d := d)
  let ν : Measure G := Measure.haar
  have hπ : IsContinuousRepresentation π :=
    continuous_prod_of_continuous_lipschitzWith' _ 1
      (fun g => ((π g).toLinearMap.isometryOfInner (hinner g)).isometry.lipschitzWith) hcont
  have hadm : Archimedean.IsAdmissible π K := by
    rw [hK]
    exact harrisUnitary_isAdmissible n d π hinner hcont ⟨nontrivial_of_ne w 0 hw0, hirr⟩
  let ρ := normCompactRepresentation K π
  let WK : Subrepresentation ρ :=
    { toSubmodule := W
      apply_mem_toSubmodule := fun k _ hz => hWK k _ hz }
  let C := W.topologicalClosure
  have hCclosed : IsClosed (C : Set H) := Submodule.isClosed_topologicalClosure W
  let P := C.starProjection
  have hCcompact (k : K) (z : H) (hz : z ∈ C) : ρ k z ∈ C := by
    have h := mem_closure_image (π (k : G)).continuous.continuousAt hz
    exact closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact hWK k u hu) h
  have hPcompact (k : K) (z : H) : P (ρ k z) = ρ k (P z) :=
    Analysis.starProjection_map_of_invariant ρ
      (fun k => ((π (k : G)).toLinearMap.isometryOfInner (hinner k)).norm_map) C hCcompact k z
  let PK : ρ.IntertwiningMap ρ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ P.toLinearMap hPcompact
  have hrecover {z : H} (hz : z ∈ C) (hfinite : IsFiniteVector ρ z) : z ∈ W :=
    mem_compactSubrepresentation_of_mem_closure K π hπ μ hadm WK hWfinite hz hfinite
  have hPW (z : H) (hz : IsFiniteVector ρ z) : P z ∈ W :=
    hrecover (C.starProjection_apply_mem z) (hz.map PK)
  let h := isExpLieAlgebra_of_isClosed G (isClosed_harrisUnitaryGroup n I d)
  let A := HarrisUnitaryLieModel n I d
  let : ChartedSpace A G := h.chartedSpace
  have : LieGroup 𝓘(ℝ, A) ∞ G := h.lieGroup ∞
  let J := 𝓘(ℝ, A)
  let c (X : A) (t : ℝ) := h.expG (t • X)
  have hc0 (X : A) : c X 0 = 1 := by simp [c, h.expG_zero]
  have hmul (a b : G) (v : H) : π (a * b) v = π a (π b v) := by
    rw [map_mul, mul_apply_eq_comp]
  have hinv (a : G) (v : H) : π a (π a⁻¹ v) = v := by
    rw [← hmul, mul_inv_cancel, map_one, one_apply_eq_self]
  have horbit (X : A) (v : H) (hv : Archimedean.IsSmoothVector J π v) :
      HasDerivAt (fun t => π (c X t) v) (lieDerivative J π X v) 0 := by
    let f (Y : A) := π (h.expG Y) v
    have hf : ContDiffAt ℝ ∞ f 0 := by
      simpa only [f, orbitMap, one_mul] using
        h.contMDiffAt_iff_expG.mp (hv (1 : G))
    have hdiff : MDifferentiableAt J 𝓘(ℝ, H) (orbitMap π v) 1 :=
      hv.mdifferentiableAt (by simp)
    have hd : lieDerivative J π X v = fderiv ℝ f 0 X := by
      rw [lieDerivative, mfderiv, ite_eq_left hdiff]
      have hchart : (extChartAt J (1 : G)) 1 = 0 := h.chart_self 1
      have hfun : writtenInExtChartAt J 𝓘(ℝ, H) (1 : G) (orbitMap π v) = f := by
        funext Y
        change π (1 * h.expG Y) v = _
        rw [one_mul]
      simp only [hchart, hfun, J, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      rfl
    rw [hd]
    simpa only [f, c, Function.comp_def, one_smul] using
      (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) ((hasDerivAt_id' 0).smul_const X) (zero_smul ℝ X).symm
  let r : K →ₜ* G := ⟨K.subtype, continuous_subtype_val⟩
  let D := DerivativeSmoothVectors J π
  let e := DerivativeSmoothVectors.derivativeCLM J π []
  have he (v : D) : e v = (DerivativeSmoothVectors.toSmooth J π v : H) := rfl
  let F : Set D := {v | IsFiniteVector ρ (e v)}
  have hF : Dense F := by
    exact CompactSmoothFiniteDensity.dense_finiteSmoothVectors π r μ harrisUnitaryCompactMatrixRep
      continuous_harrisUnitaryCompactMatrixRep harrisUnitaryCompactMatrixRep_injective
  have hweak (X : A) (v : H) (hv : Archimedean.IsSmoothVector J π v)
      (u : H) (hu : Archimedean.IsSmoothVector J π u) :
      ⟪P (lieDerivative J π X v), u⟫_ℂ + ⟪P v, lieDerivative J π X u⟫_ℂ = 0 := by
    let T := DerivativeSmoothVectors.derivativeCLM J π [X]
    have hT (z : D) : T z = lieDerivative J π X (e z) := by
      simp [T, he, iteratedLieDerivative]
    let B (z y : D) := ⟪P (T z), e y⟫_ℂ + ⟪P (e z), T y⟫_ℂ
    have hfinite (z : D) (hz : z ∈ F) (y : D) (hy : y ∈ F) : B z y = 0 := by
      have ht := isHarrisUnitaryTangent_exp X
      obtain ⟨a, ha, hda⟩ := hWX (c X) _ ht (P (e z)) (hPW _ hz)
      obtain ⟨b, hb, hdb⟩ := hWX (c X) _ ht (P (e y)) (hPW _ hy)
      have hdz : HasDerivAt (fun t => π (c X t) (e z)) (T z) 0 := by
        rw [hT, he]
        exact horbit X _ (DerivativeSmoothVectors.toSmooth J π z).property
      have hdy : HasDerivAt (fun t => π (c X t) (e y)) (T y) 0 := by
        rw [hT, he]
        exact horbit X _ (DerivativeSmoothVectors.toSmooth J π y).property
      have h₁ := inner_orbit_derivatives π hinner (hc0 X) hdz hdb
      have h₂ := inner_orbit_derivatives π hinner (hc0 X) hda hdy
      have h₃ := inner_orbit_derivatives π hinner (hc0 X) hda hdb
      have haC : a ∈ C := Submodule.le_topologicalClosure W ha
      have hbC : b ∈ C := Submodule.le_topologicalClosure W hb
      rw [← Analysis.inner_starProjection_left_of_mem C (e z) hbC] at h₁
      rw [← Analysis.inner_starProjection_right_of_mem C (e y) haC] at h₂
      change ⟪P (T z), e y⟫_ℂ + ⟪P (e z), T y⟫_ℂ = 0
      rw [Submodule.inner_starProjection_left_eq_right]
      linear_combination h₁ + h₂ - h₃
    have hleft (y : D) (hy : y ∈ F) (z : D) : B z y = 0 :=
      (Set.EqOn.closure (fun z hz => hfinite z hz y hy)
        ((((P.comp T).continuous).inner continuous_const).add
          ((P.comp e).continuous.inner continuous_const)) continuous_const) (hF z)
    have hall (z y : D) : B z y = 0 :=
      (Set.EqOn.closure (fun y hy => hleft y hy z)
        ((continuous_const.inner e.continuous).add (continuous_const.inner T.continuous))
        continuous_const) (hF y)
    let z := (DerivativeSmoothVectors.toSmooth J π).symm ⟨v, hv⟩
    let y := (DerivativeSmoothVectors.toSmooth J π).symm ⟨u, hu⟩
    have hz : e z = v := by rw [he, LinearEquiv.apply_symm_apply]
    have hy : e y = u := by rw [he, LinearEquiv.apply_symm_apply]
    simpa only [B, hT, hz, hy] using hall z y
  have hshift (X : A) (v : H) (hv : Archimedean.IsSmoothVector J π v) (s : ℝ) :
      HasDerivAt (fun t => π (c X t) v) (lieDerivative J π X (π (c X s) v)) s := by
    have hd := horbit X _ (Archimedean.isSmoothVector_apply J π hv (c X s))
    rw [← sub_self s] at hd
    refine (hd.comp_sub_const s s).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change π (c X t) v = π (c X (t - s)) (π (c X s) v)
    rw [← hmul]
    change π (h.expG (t • X)) v = π (h.expG ((t - s) • X) * h.expG (s • X)) v
    rw [← h.expG_add_smul, sub_add_cancel]
  have hcoef (X : A) (s : ℝ) (v : H) (hv : Archimedean.IsSmoothVector J π v)
      (u : H) (hu : Archimedean.IsSmoothVector J π u) :
      ⟪P (π (c X s) v), π (c X s) u⟫_ℂ = ⟪P v, u⟫_ℂ := by
    have hd (t : ℝ) : HasDerivAt (fun t => ⟪P (π (c X t) v), π (c X t) u⟫_ℂ) 0 t := by
      have hp : HasDerivAt (fun t => P (π (c X t) v))
          (P (lieDerivative J π X (π (c X t) v))) t :=
        (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hshift X v hv t)
      exact (hp.inner ℂ (hshift X u hu t)).congr_deriv ((add_comm _ _).trans
        (hweak X _ (Archimedean.isSmoothVector_apply J π hv (c X t))
          _ (Archimedean.isSmoothVector_apply J π hu (c X t))))
    have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s 0
    simpa only [hc0, map_one, one_apply_eq_self] using hconst
  have hdense : Dense (Archimedean.smoothVectors J π : Set H) := lieGroupSmoothDensity A G ν H π hcont
  have hPexp (X : A) (s : ℝ) (v : H) : P (π (c X s) v) = π (c X s) (P v) := by
    let g := c X s
    have hleft (u : H) (hu : Archimedean.IsSmoothVector J π u) (z : H) :
        ⟪P (π g z), π g u⟫_ℂ = ⟪P z, u⟫_ℂ :=
      (Set.EqOn.closure (fun v hv => hcoef X s v hv u hu)
        ((P.comp (π g)).continuous.inner continuous_const)
        (P.continuous.inner continuous_const)) (hdense z)
    have hall (u : H) : ⟪P (π g v), π g u⟫_ℂ = ⟪P v, u⟫_ℂ :=
      (Set.EqOn.closure (fun u hu => hleft u hu v)
        (continuous_const.inner (π g).continuous) (continuous_const.inner continuous_id)) (hdense u)
    apply ext_inner_right ℂ
    intro u
    have h := (hall (π g⁻¹ u)).trans (hinner g (P v) (π g⁻¹ u)).symm
    simpa only [hinv] using h
  let S : Subgroup G :=
    { carrier := {g | ∀ v, P (π g v) = π g (P v)}
      one_mem' := by simp only [mem_ofPred_eq, map_one, one_apply_eq_self, implies_true]
      mul_mem' := by
        intro a b ha hb v
        simp only [mem_ofPred_eq] at ha hb ⊢
        simp only [hmul, ha, hb]
      inv_mem' := by
        intro g hg v
        have hh := congrArg (π g⁻¹) (hg (π g⁻¹ v))
        rw [hinv, ← hmul, inv_mul_cancel, map_one, one_apply_eq_self] at hh
        exact hh.symm }
  have hS : S = ⊤ := harrisUnitaryGroup_eq_top_of_compact_exp (by omega) S
    (fun g hg => hPcompact ⟨g, hg⟩)
    (fun X => by
      change ∀ v, P (π (h.expG X) v) = π (h.expG X) (P v)
      simpa only [c, one_smul] using hPexp X 1)
  have hCinv (g : G) (v : H) (hv : v ∈ C) : π g v ∈ C := by
    have hg : g ∈ S := by rw [hS]; exact Subgroup.mem_top g
    have hp : P v = v := Submodule.starProjection_eq_self_iff.mpr hv
    exact Submodule.starProjection_eq_self_iff.mp ((hg v).trans (congrArg (π g) hp))
  have hC0 : C ≠ ⊥ := fun hbot => hW0 (bot_unique (hbot ▸ Submodule.le_topologicalClosure W))
  have hC := (hirr C hCclosed hCinv).resolve_left hC0
  exact hrecover (hC ▸ Submodule.mem_top) hx

end Langlands.Shimura
