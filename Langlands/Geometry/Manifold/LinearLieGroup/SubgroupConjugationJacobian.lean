import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationJacobian

/-! # The transverse Jacobian of conjugation along a Lie subgroup -/

noncomputable section

open Filter NormedSpace Set

open scoped Topology

set_option autoImplicit false

namespace Langlands.LinearLieGroup

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The two maps agree on `W`, and their quotients differ by composition with `S`. -/
theorem det_relativeSliceMap (W : Submodule ℝ V) (q a S : V →ₗ[ℝ] V) (hq : ∀ v, q v ∈ W)
    (ha : ∀ w ∈ W, a w = 0) (hS : W ≤ W.comap S) :
    LinearMap.det (S ∘ₗ a + q) = LinearMap.det (W.mapQ W S hS) * LinearMap.det (a + q) := by
  have hSa : ∀ w ∈ W, (S ∘ₗ a) w = 0 := fun w hw => by
    rw [LinearMap.comp_apply, ha w hw, map_zero]
  have hΘ : W ≤ W.comap (a + q) := fun w hw => by
    simpa only [Submodule.mem_comap, LinearMap.add_apply, ha w hw, zero_add] using hq w
  have hΨ : W ≤ W.comap (S ∘ₗ a + q) := fun w hw => by
    simpa only [Submodule.mem_comap, LinearMap.add_apply, hSa w hw, zero_add] using hq w
  have hr : (S ∘ₗ a + q).restrict hΨ = (a + q).restrict hΘ := by
    ext ⟨w, hw⟩
    simp only [LinearMap.restrict_apply, LinearMap.add_apply, ha w hw, hSa w hw, zero_add]
  have hcomp : W.mapQ W (S ∘ₗ a + q) hΨ = (W.mapQ W S hS) ∘ₗ (W.mapQ W (a + q) hΘ) := by
    ext v
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    rw [Submodule.Quotient.eq]
    have he : (S ∘ₗ a + q) v - S ((a + q) v) = q v - S (q v) := by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
      abel
    rw [he]
    exact W.sub_mem (hq v) (hS (hq v))
  rw [LinearMap.det_eq_det_mul_det W _ hΨ, LinearMap.det_eq_det_mul_det W _ hΘ,
    hr, hcomp, LinearMap.det_comp, mul_left_comm]

end LinearAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [FiniteDimensional ℝ 𝔸] {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {d : ℕ}

/-- The exponential Lie algebra of a subgroup of `G`, viewed as a subspace of
the ambient Lie algebra `𝔤`. -/
abbrev IsExpLieSubgroup (H : Subgroup G) (W : Submodule ℝ 𝔤) : Prop :=
  IsExpLieAlgebra (H.map G.subtype) (W.map 𝔤.subtype)

namespace IsExpLieAlgebra

variable (h : IsExpLieAlgebra G 𝔤)

omit [FiniteDimensional ℝ 𝔸] in
theorem expG_mem_of_isExpLieSubgroup {H : Subgroup G} {W : Submodule ℝ 𝔤}
    (hH : IsExpLieSubgroup H W) {Y : 𝔤} (hY : Y ∈ W) : h.expG Y ∈ H := by
  obtain ⟨a, ha, he⟩ := hH.expUnit_mem _ ⟨Y, hY, rfl⟩
  exact (Subtype.ext he : a = h.expG Y) ▸ ha

omit [FiniteDimensional ℝ 𝔸] in
/-- In the subgroup, elements close to the identity have a short logarithm in `W`. -/
theorem exists_nhds_expG_of_isExpLieSubgroup {H : Subgroup G} {W : Submodule ℝ 𝔤}
    (hH : IsExpLieSubgroup H W) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ 𝓝 (1 : G), ∀ a ∈ H, a ∈ N → ∃ Y ∈ W, ‖Y‖ < ε ∧ a = h.expG Y := by
  let k : IsExpLieAlgebra (H.map G.subtype) (W.map 𝔤.subtype) := hH
  let U := k.nhd ∩ Metric.ball (0 : 𝔸) ε
  let V := expPartialHomeomorph 𝔸 '' U
  have hV : IsOpen V :=
    (expPartialHomeomorph 𝔸).isOpen_image_of_subset_source
      (k.isOpen_nhd.inter Metric.isOpen_ball) (fun _ hx => k.nhd_subset hx.1)
  have h1 : (1 : 𝔸) ∈ V :=
    ⟨0, ⟨k.zero_mem_nhd, Metric.mem_ball_self hε⟩, NormedSpace.exp_zero⟩
  refine ⟨_, (hV.preimage (continuous_val_val G)).mem_nhds h1, ?_⟩
  intro a ha haN
  obtain ⟨Y, hY, he⟩ := haN
  have hYu : expUnit 𝔸 Y = (a : 𝔸ˣ) := Units.ext he
  have hYW := k.mem_of_mem_nhd hY.1 (hYu ▸ Subgroup.mem_map_of_mem G.subtype ha)
  obtain ⟨Z, hZ, rfl⟩ := hYW
  exact ⟨Z, hZ, by simpa [Metric.mem_ball, dist_zero_right] using hY.2, Subtype.ext hYu.symm⟩

/-- The adjoint action of the subgroup preserves `W`. -/
theorem adjoint_mem_of_isExpLieSubgroup {H : Subgroup G} {W : Submodule ℝ 𝔤}
    (hH : IsExpLieSubgroup H W) {a : G} (ha : a ∈ H) {Y : 𝔤} (hY : Y ∈ W) :
    h.adjoint a Y ∈ W := by
  let k : IsExpLieAlgebra (H.map G.subtype) (W.map 𝔤.subtype) := hH
  let a' : H.map G.subtype := ⟨a, Subgroup.mem_map_of_mem G.subtype ha⟩
  let Y' : W.map 𝔤.subtype := ⟨Y, ⟨Y, hY, rfl⟩⟩
  obtain ⟨Z, hZ, he⟩ := (k.adjoint a' Y').property
  exact (Subtype.ext he : Z = h.adjoint a Y) ▸ hZ

/-- The ratio of conjugation and translation Jacobians is the determinant of
`1 - Ad(u⁻¹)` on the quotient by the Lie algebra of the subgroup. -/
theorem det_leftJacobian_conjugationChart_of_subgroup (b : Module.Basis (Fin d) ℝ 𝔤) {W : Submodule ℝ 𝔤}
    {p : 𝔤 →ₗ[ℝ] 𝔤} (hpW : ∀ z, p z ∈ W) (hp : ∀ z ∈ W, p z = z)
    {H : Subgroup G} (hH : IsExpLieSubgroup H W) (u₀ : G) (v : Fin d → ℝ)
    (hS : W ≤ W.comap
      (LinearMap.id - (h.adjoint (u₀ * h.expG (sliceY b p v))⁻¹).toLinearMap)) :
    (leftJacobian b (h.conjugationChart b p u₀) v).det =
      LinearMap.det (W.mapQ W _ hS) * (leftJacobian b (h.translationChart b p) v).det := by
  set XA : (Fin d → ℝ) →L[ℝ] 𝔸 := ambientCLM (sliceX b p) with hXA
  set YA : (Fin d → ℝ) →L[ℝ] 𝔸 := ambientCLM (sliceY b p) with hYA
  set E : G := h.expG (sliceX b p v) with hE
  set u : G := u₀ * h.expG (sliceY b p v) with hu
  -- the maps into `𝔸ˣ`
  have hΨ : (fun w => ((h.conjugationChart b p u₀ w : G) : 𝔸ˣ)) =
      fun w => expUnit 𝔸 (XA w) * ((u₀ : 𝔸ˣ) * expUnit 𝔸 (YA w)) * (expUnit 𝔸 (XA w))⁻¹ := by
    funext w
    simp only [conjugationChart, Subgroup.coe_mul, h.coe_expG_neg_eq]
    rfl
  have hΘ : (fun w => ((h.translationChart b p w : G) : 𝔸ˣ)) =
      fun w => expUnit 𝔸 (YA w) * (expUnit 𝔸 (XA w))⁻¹ := by
    funext w
    simp only [translationChart, Subgroup.coe_mul, h.coe_expG_neg_eq]
    rfl
  have dX := differentiableAt_expUnit_comp XA v
  have dY := differentiableAt_expUnit_comp YA v
  have dXi : DifferentiableAt ℝ (fun w => (((expUnit 𝔸 (XA w))⁻¹ : 𝔸ˣ) : 𝔸)) v := by
    simp only [coe_expUnit_inv]
    exact differentiableAt_expUnit_comp (-XA) v
  have dc : DifferentiableAt ℝ (fun _ : Fin d → ℝ => ((u₀ : 𝔸ˣ) : 𝔸)) v :=
    differentiableAt_const _
  have dcY : DifferentiableAt ℝ (fun w => (((u₀ : 𝔸ˣ) * expUnit 𝔸 (YA w) : 𝔸ˣ) : 𝔸)) v := by
    simp only [Units.val_mul]
    exact dc.mul dY
  have dXcY : DifferentiableAt ℝ
      (fun w => ((expUnit 𝔸 (XA w) * ((u₀ : 𝔸ˣ) * expUnit 𝔸 (YA w)) : 𝔸ˣ) : 𝔸)) v := by
    simp only [Units.val_mul]
    simp only [Units.val_mul] at dcY
    exact dX.mul dcY
  let B := leftDeriv (fun w => expUnit 𝔸 (YA w)) v
  have hB (x : Fin d → ℝ) : B x ∈ W.map 𝔤.subtype :=
    (show IsExpLieAlgebra (H.map G.subtype) (W.map 𝔤.subtype) from hH).inv_mul_fderiv_mem
      (Ψ := fun w => ⟨expUnit 𝔸 (YA w),
      hH.expUnit_mem _ ⟨sliceY b p w, hpW _, rfl⟩⟩) dY x
  let q : 𝔤 →ₗ[ℝ] 𝔤 := LinearMap.codRestrict 𝔤
    ((B : (Fin d → ℝ) →ₗ[ℝ] 𝔸) ∘ₗ (b.equivFun : 𝔤 →ₗ[ℝ] (Fin d → ℝ)))
    (fun z => by
      obtain ⟨y, _, he⟩ := hB (b.equivFun z)
      exact he ▸ y.property)
  have hq_val (x : Fin d → ℝ) : ((q (b.equivFun.symm x) : 𝔤) : 𝔸) = B x := by
    change B (b.equivFun (b.equivFun.symm x)) = B x
    rw [b.equivFun.apply_symm_apply]
  have hq (z : 𝔤) : q z ∈ W := by
    obtain ⟨y, hy, he⟩ := hB (b.equivFun z)
    exact (Subtype.ext he : y = q z) ▸ hy
  -- the `X`-factor: values in `𝔤`, vanishing on `W`
  set A : (Fin d → ℝ) →L[ℝ] 𝔸 := leftDeriv (fun w => expUnit 𝔸 (XA w)) v with hA
  have hAmem : ∀ x, A x ∈ 𝔤 := fun x =>
    h.inv_mul_fderiv_mem (Ψ := fun w => h.expG (sliceX b p w)) dX x
  have hAW : ∀ z ∈ W, A (b.equivFun z) = 0 := by
    intro z hz
    rw [hA, leftDeriv_expUnit_comp_apply]
    have : XA (b.equivFun z) = 0 := by
      simp [hXA, sliceX, hp z hz]
    rw [this, map_zero, mul_zero]
  let a : 𝔤 →ₗ[ℝ] 𝔤 := LinearMap.codRestrict 𝔤
    (-((A : (Fin d → ℝ) →ₗ[ℝ] 𝔸) ∘ₗ (b.equivFun : 𝔤 →ₗ[ℝ] (Fin d → ℝ))))
    (fun z => 𝔤.neg_mem (hAmem _))
  have ha_val : ∀ x, ((a (b.equivFun.symm x) : 𝔤) : 𝔸) = -A x := by
    intro x
    change -(A (b.equivFun (b.equivFun.symm x))) = -A x
    rw [b.equivFun.apply_symm_apply]
  have ha : ∀ z ∈ W, a z = 0 := by
    intro z hz
    apply Subtype.ext
    change -(A (b.equivFun z)) = 0
    rw [hAW z hz, neg_zero]
  set S : 𝔤 →ₗ[ℝ] 𝔤 := LinearMap.id - (h.adjoint u⁻¹).toLinearMap with hSdef
  set T₀ : 𝔤 →ₗ[ℝ] 𝔤 := (h.adjoint E).toLinearMap with hT₀
  -- left derivatives of the two charts
  have hldΘ : ∀ x, leftDeriv (fun w => ((h.translationChart b p w : G) : 𝔸ˣ)) v x =
      (((T₀ ∘ₗ (a + q)) (b.equivFun.symm x) : 𝔤) : 𝔸) := by
    intro x
    rw [hΘ, leftDeriv_mul dY dXi, leftDeriv_inv dX]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hT₀, LinearEquiv.coe_coe,
      adjoint_val, Submodule.coe_add, ha_val, hq_val]
    show ((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) * B x * (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸) +
        -(((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) * A x * (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸)) =
      ((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) * (-A x + B x) * (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸)
    noncomm_ring
  have hldΨ : ∀ x, leftDeriv (fun w => ((h.conjugationChart b p u₀ w : G) : 𝔸ˣ)) v x =
      (((T₀ ∘ₗ (S ∘ₗ a + q)) (b.equivFun.symm x) : 𝔤) : 𝔸) := by
    intro x
    rw [hΨ, leftDeriv_mul dXcY dXi, leftDeriv_mul dX dcY, leftDeriv_mul dc dY, leftDeriv_inv dX,
      leftDeriv_const]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hT₀, hSdef, LinearEquiv.coe_coe,
      adjoint_val, Submodule.coe_add, ha_val, hq_val, LinearMap.sub_apply, LinearMap.id_apply,
      Submodule.coe_sub]
    show ((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) *
          ((((u : 𝔸ˣ))⁻¹ : 𝔸ˣ) * A x * ((u : 𝔸ˣ) : 𝔸) +
            ((((expUnit 𝔸 (YA v))⁻¹ : 𝔸ˣ) : 𝔸) * 0 * ((expUnit 𝔸 (YA v) : 𝔸ˣ) : 𝔸) + B x)) *
          (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸) +
        -(((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) * A x * (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸)) =
      ((expUnit 𝔸 (XA v) : 𝔸ˣ) : 𝔸) *
          (-A x - (((u : 𝔸ˣ))⁻¹ : 𝔸ˣ) * -A x * ((u : 𝔸ˣ) : 𝔸) + B x) *
        (((expUnit 𝔸 (XA v))⁻¹ : 𝔸ˣ) : 𝔸)
    noncomm_ring
  rw [det_leftJacobian_of_eq b _ hldΨ]
  rw [det_leftJacobian_of_eq b _ hldΘ]
  rw [LinearMap.det_comp, LinearMap.det_comp, det_relativeSliceMap W q a S hq ha hS]
  ring

end IsExpLieAlgebra

end Langlands.LinearLieGroup
