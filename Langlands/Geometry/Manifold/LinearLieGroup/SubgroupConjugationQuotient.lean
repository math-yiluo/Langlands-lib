import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward
import Langlands.Geometry.Manifold.LinearLieGroup.SubgroupConjugationJacobian

/-! # The conjugation quotient of a Lie subgroup

The simultaneous action by left multiplication on `G` and conjugation on `H` defines
the quotient `(G × H) / H`. The map to `G` induced by `(x, u) ↦ x⁻¹ u x` has local
charts at the points where the transverse adjoint determinant is nonzero.
-/

noncomputable section

open Set Filter NormedSpace Topology

open scoped Topology

set_option autoImplicit false

namespace Langlands.LinearLieGroup

variable {G : Type*} [Group G] (H : Subgroup G)

private def translatePair (a : H) (z : G × H) : G × H :=
  ((a : G) * z.1, a * z.2 * a⁻¹)

private theorem translatePair_mul (a b : H) (z : G × H) :
    translatePair H (a * b) z = translatePair H a (translatePair H b z) := by
  apply Prod.ext
  · simp [translatePair, mul_assoc]
  · simp [translatePair, mul_inv_rev, mul_assoc]

private theorem translatePair_one (z : G × H) : translatePair H 1 z = z := by
  simp [translatePair]

/-- The orbit relation for simultaneous left multiplication and conjugation by `H`. -/
def conjugationSetoid : Setoid (G × H) where
  r z w := ∃ a : H, translatePair H a z = w
  iseqv := by
    constructor
    · exact fun z => ⟨1, translatePair_one H z⟩
    · rintro z w ⟨a, rfl⟩
      exact ⟨a⁻¹, by rw [← translatePair_mul, inv_mul_cancel, translatePair_one]⟩
    · rintro z w t ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨b * a, translatePair_mul H b a z⟩

/-- The quotient of `G × H` by `(x, u) ∼ (a x, a u a⁻¹)` for `a ∈ H`. -/
abbrev ConjugationQuotient := Quotient (conjugationSetoid H)

namespace ConjugationQuotient

/-- The class of a representative of the conjugation quotient. -/
def mk (x : G) (u : H) : ConjugationQuotient H :=
  Quotient.mk (conjugationSetoid H) (x, u)

theorem mk_eq_mk_iff {x y : G} {u v : H} :
    mk H x u = mk H y v ↔ ∃ a : H, (a : G) * x = y ∧ a * u * a⁻¹ = v := by
  rw [mk, mk, Quotient.eq]
  exact exists_congr fun _ => Prod.ext_iff

@[simp] theorem mk_translate (a : H) (x : G) (u : H) :
    mk H ((a : G) * x) (a * u * a⁻¹) = mk H x u :=
  ((mk_eq_mk_iff H).2 ⟨a, rfl, rfl⟩).symm

/-- Descent of a function invariant under the simultaneous action. -/
def lift {A : Sort*} (f : G → H → A)
    (hf : ∀ (a : H) (x : G) (u : H), f ((a : G) * x) (a * u * a⁻¹) = f x u) :
    ConjugationQuotient H → A :=
  Quotient.lift (fun z : G × H => f z.1 z.2) (by
    rintro ⟨x, u⟩ w ⟨a, rfl⟩
    exact (hf a x u).symm)

@[simp] theorem lift_mk {A : Sort*} (f : G → H → A) (hf) (x : G) (u : H) :
    lift H f hf (mk H x u) = f x u :=
  rfl

/-- Conjugate the subgroup element by the inverse of the first coordinate. -/
def conjugate : ConjugationQuotient H → G :=
  lift H (fun x u => x⁻¹ * (u : G) * x) (by
    intro a x u
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group)

@[simp] theorem conjugate_mk (x : G) (u : H) :
    conjugate H (mk H x u) = x⁻¹ * (u : G) * x :=
  rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

private theorem continuous_translatePair (a : H) : Continuous (translatePair H a) :=
  (continuous_const.mul continuous_fst).prodMk
    ((continuous_const.mul continuous_snd).mul continuous_const)

/-- The projection to the conjugation quotient is open. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap (fun z : G × H => mk H z.1 z.2) := by
  let q := @Quotient.mk' _ (conjugationSetoid H)
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  refine IsOpenQuotientMap.of_isOpenMap_isQuotientMap ?_ hq
  intro U hU
  apply hq.isOpen_preimage.1
  have he : q ⁻¹' (q '' U) = ⋃ a : H, translatePair H a ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨a, rfl⟩ := Quotient.eq'.1 hwz
      refine mem_iUnion.2 ⟨a⁻¹, ?_⟩
      simpa only [mem_preimage, ← translatePair_mul, inv_mul_cancel, translatePair_one] using hw
    · intro hz
      obtain ⟨a, ha⟩ := mem_iUnion.1 hz
      refine ⟨translatePair H a z, ha, (Quotient.sound ?_).symm⟩
      exact ⟨a, rfl⟩
  change IsOpen (q ⁻¹' (q '' U))
  rw [he]
  exact isOpen_iUnion fun a => hU.preimage (continuous_translatePair H a)

instance [SecondCountableTopology G] : SecondCountableTopology (ConjugationQuotient H) := by
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  exact (isOpenQuotientMap_mk H).secondCountableTopology

instance : MeasurableSpace (ConjugationQuotient H) :=
  borel _

instance : BorelSpace (ConjugationQuotient H) :=
  ⟨rfl⟩

omit [IsTopologicalGroup G] in
theorem continuous_lift {A : Type*} [TopologicalSpace A] (f : G → H → A) (hf)
    (hc : Continuous (fun z : G × H => f z.1 z.2)) : Continuous (lift H f hf) :=
  hc.quotient_lift _

@[fun_prop] theorem continuous_conjugate : Continuous (conjugate H) :=
  continuous_lift H _ _ ((continuous_fst.inv.mul
    (continuous_subtype_val.comp continuous_snd)).mul continuous_fst)

end ConjugationQuotient

namespace IsExpLieAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [FiniteDimensional ℝ 𝔸] {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {d : ℕ}
  (h : IsExpLieAlgebra G 𝔤) (b : Module.Basis (Fin d) ℝ 𝔤)
  {p : 𝔤 →ₗ[ℝ] 𝔤} {H : Subgroup G} {W : Submodule ℝ 𝔤}
  (hpW : ∀ z, p z ∈ W) (hH : IsExpLieSubgroup H W)

omit [FiniteDimensional ℝ 𝔸] in
/-- The subgroup coordinate `exp Y` of a slice parameter. -/
def subgroupSliceExp (v : Fin d → ℝ) : H :=
  ⟨h.expG (sliceY b p v), h.expG_mem_of_isExpLieSubgroup hH (hpW _)⟩

omit [FiniteDimensional ℝ 𝔸] in
@[simp] theorem coe_subgroupSliceExp (v : Fin d → ℝ) :
    (h.subgroupSliceExp b hpW hH v : G) = h.expG (sliceY b p v) :=
  rfl

omit [FiniteDimensional ℝ 𝔸] in
@[simp] theorem subgroupSliceExp_zero : h.subgroupSliceExp b hpW hH 0 = 1 :=
  Subtype.ext (by rw [coe_subgroupSliceExp, map_zero, h.expG_zero]; rfl)

omit [FiniteDimensional ℝ 𝔸] in
theorem continuous_subgroupSliceExp : Continuous (h.subgroupSliceExp b hpW hH) :=
  (h.continuous_expG.comp (sliceY b p).continuous_of_finiteDimensional).subtype_mk _

/-- The coordinate map to `(G × H) / H` based at the class of `(g₀, u₀)`. -/
def subgroupOrbitChart (g₀ : G) (u₀ : H) (v : Fin d → ℝ) : ConjugationQuotient H :=
  ConjugationQuotient.mk H (h.expG (-sliceX b p v) * g₀)
    (u₀ * h.subgroupSliceExp b hpW hH v)

omit [FiniteDimensional ℝ 𝔸] in
@[simp] theorem subgroupOrbitChart_zero (g₀ : G) (u₀ : H) :
    h.subgroupOrbitChart b hpW hH g₀ u₀ 0 = ConjugationQuotient.mk H g₀ u₀ := by
  simp [subgroupOrbitChart, h.expG_zero]

omit [FiniteDimensional ℝ 𝔸] in
theorem continuous_subgroupOrbitChart (g₀ : G) (u₀ : H) :
    Continuous (h.subgroupOrbitChart b hpW hH g₀ u₀) :=
  (ConjugationQuotient.isOpenQuotientMap_mk H).continuous.comp
    (((h.continuous_expG.comp (sliceX b p).continuous_of_finiteDimensional.neg).mul_const g₀).prodMk
      ((h.continuous_subgroupSliceExp b hpW hH).const_mul u₀))

omit [FiniteDimensional ℝ 𝔸] in
theorem conjugate_subgroupOrbitChart (g₀ : G) (u₀ : H) (v : Fin d → ℝ) :
    ConjugationQuotient.conjugate H (h.subgroupOrbitChart b hpW hH g₀ u₀ v) =
      g₀⁻¹ * h.conjugationChart b p u₀ v * g₀ := by
  simp only [subgroupOrbitChart, ConjugationQuotient.conjugate_mk, Subgroup.coe_mul,
    coe_subgroupSliceExp, conjugationChart, h.expG_neg]
  group

include hpW hH in
/-- Small coordinate boxes on which translation by the subgroup has a unique slice
decomposition. The subgroup exponential and short logarithm give the two local conditions. -/
theorem exists_subgroup_sliceBox_hasUniqueDecomposition (hp : ∀ z, p (p z) = p z)
    (hWp : ∀ z ∈ W, p z = z) {U : Set (Fin d → ℝ)} (hU : U ∈ 𝓝 0)
    (hinj : InjOn (h.translationChart b p) U) :
    ∃ r r₀ : ℝ, 0 < r ∧ r ≤ r₀ ∧ sliceBox b p r₀ r₀ ⊆ U ∧
      h.HasUniqueDecomposition b p H (sliceBox b p r r₀) := by
  have hadd : Continuous fun z : 𝔤 × 𝔤 => b.equivFun (z.1 + z.2) :=
    (b.equivFun : 𝔤 →ₗ[ℝ] (Fin d → ℝ)).continuous_of_finiteDimensional.comp
      (continuous_fst.add continuous_snd)
  have hpre : (fun z : 𝔤 × 𝔤 => b.equivFun (z.1 + z.2)) ⁻¹' U ∈ 𝓝 (0 : 𝔤 × 𝔤) :=
    hadd.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hbox : sliceBox b p r₀ r₀ ⊆ U := by
    intro v hv
    have hmem : (sliceX b p v, sliceY b p v) ∈ Metric.ball (0 : 𝔤 × 𝔤) r₀ := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt hv.1 hv.2
    simpa only [mem_preimage, sliceX_add_sliceY, LinearEquiv.apply_symm_apply] using hball hmem
  obtain ⟨N, hN, hNH⟩ := h.exists_nhds_expG_of_isExpLieSubgroup hH hr₀
  have hprod : Continuous fun z : 𝔤 × 𝔤 => h.expG (-z.1) * h.expG z.2 :=
    (h.continuous_expG.comp continuous_fst.neg).mul (h.continuous_expG.comp continuous_snd)
  have hpreN : (fun z : 𝔤 × 𝔤 => h.expG (-z.1) * h.expG z.2) ⁻¹' N ∈ 𝓝 (0 : 𝔤 × 𝔤) :=
    hprod.continuousAt.preimage_mem_nhds (by simpa using hN)
  obtain ⟨ε, hε, hballN⟩ := Metric.mem_nhds_iff.1 hpreN
  refine ⟨min ε r₀, r₀, lt_min hε hr₀, min_le_right _ _, hbox, ?_⟩
  intro v₁ hv₁ v₂ hv₂ a ha he
  refine h.eq_of_translationChart_eq_mul b hp hpW hWp
    (fun Y hY => h.expG_mem_of_isExpLieSubgroup hH hY) (min_le_right _ _)
    (hinj.mono hbox) hNH ?_ hv₁ hv₂ ha he
  intro w₁ hw₁ w₂ hw₂
  refine hballN (a := (sliceX b p w₁, sliceX b p w₂)) ?_
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact max_lt (hw₁.1.trans_le (min_le_left _ _)) (hw₂.1.trans_le (min_le_left _ _))

omit [FiniteDimensional ℝ 𝔸] in
/-- On a box with unique slice decomposition, the quotient chart has open image.
Within the image of the translation chart, remove the subgroup coordinate of
the first component and test whether the resulting second component is in the
subgroup box at `u₀`. -/
theorem isOpen_subgroupOrbitChart_image (hp : ∀ z, p (p z) = p z) {r r₀ : ℝ}
    (hr : 0 < r) (hr₀ : 0 < r₀)
    (hUD : h.HasUniqueDecomposition b p H (sliceBox b p r r₀))
    (g₀ : G) (u₀ : H) (e : OpenPartialHomeomorph (Fin d → ℝ) G)
    (hVe : sliceBox b p r r₀ ⊆ e.source) (he : EqOn e (h.translationChart b p) e.source) :
    IsOpen (h.subgroupOrbitChart b hpW hH g₀ u₀ '' sliceBox b p r r₀) := by
  let V := sliceBox b p r r₀
  let Θ := h.translationChart b p
  let C := h.subgroupOrbitChart b hpW hH g₀ u₀
  let E := h.subgroupSliceExp b hpW hH
  let Q : G × H → ConjugationQuotient H := fun z => ConjugationQuotient.mk H z.1 z.2
  let D : G × H → G := fun z => z.1 * g₀⁻¹
  let F : G × H → H := fun z =>
    u₀⁻¹ * ((E (e.symm (D z)))⁻¹ * z.2 * E (e.symm (D z)))
  let O := D ⁻¹' (Θ '' V) ∩ (fun z => (F z : G)) ⁻¹' (Θ '' V)
  have h0 : (0 : Fin d → ℝ) ∈ V := by simp [V, sliceBox, hr, hr₀]
  have hopen : IsOpen (Θ '' V) := by
    rw [← (he.mono hVe).image_eq]
    exact e.isOpen_image_of_subset_source (isOpen_sliceBox b r r₀) hVe
  have hD : Continuous D := continuous_fst.mul_const _
  have hD' : MapsTo D (D ⁻¹' (Θ '' V)) e.target := by
    rintro z ⟨v, hv, hvz⟩
    rw [← hvz]
    change (h.translationChart b p v) ∈ e.target
    rw [← he (hVe hv)]
    exact e.map_source (hVe hv)
  have hE : ContinuousOn (fun z => E (e.symm (D z))) (D ⁻¹' (Θ '' V)) :=
    (h.continuous_subgroupSliceExp b hpW hH).comp_continuousOn
      (e.continuousOn_symm.comp hD.continuousOn hD')
  have hF : ContinuousOn (fun z => (F z : G)) (D ⁻¹' (Θ '' V)) :=
    continuous_subtype_val.comp_continuousOn
      (continuousOn_const.mul ((hE.inv.mul continuous_snd.continuousOn).mul hE))
  have hO : IsOpen O := hF.isOpen_inter_preimage (hopen.preimage hD) hopen
  have hsymm : ∀ v ∈ V, e.symm (Θ v) = v := by
    intro v hv
    change e.symm (h.translationChart b p v) = v
    rw [← he (hVe hv), e.left_inv (hVe hv)]
  have hcombine : ∀ v ∈ V, ∀ w ∈ V,
      b.equivFun (sliceX b p v + sliceY b p w) ∈ V :=
    fun _ hv _ hw => equivFun_add_mem_sliceBox b hp hv.1 hw.2
  have himage : C '' V = Q '' O := by
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      let vX := b.equivFun (sliceX b p v + sliceY b p 0)
      let vY := b.equivFun (sliceX b p 0 + sliceY b p v)
      let z : G × H := (h.expG (-sliceX b p v) * g₀, u₀ * E v)
      have hvX : vX ∈ V := hcombine v hv 0 h0
      have hvY : vY ∈ V := hcombine 0 h0 v hv
      have hΘX : Θ vX = D z := by
        rw [show Θ vX = h.expG (sliceY b p 0) * h.expG (-sliceX b p v) from
          h.translationChart_equivFun_add b hp v 0, map_zero, h.expG_zero, one_mul]
        simp [D, z, mul_assoc]
      have hEX : E vX = 1 := by
        apply Subtype.ext
        change h.expG (sliceY b p vX) = 1
        rw [sliceY_equivFun_add b (proj_sliceX b hp v) (proj_sliceY b hp 0), map_zero, h.expG_zero]
      have hFz : F z = E v := by
        simp [F, ← hΘX, hsymm vX hvX, hEX, z, mul_assoc]
      have hΘY : Θ vY = (F z : G) := by
        rw [hFz, show Θ vY = h.expG (sliceY b p v) * h.expG (-sliceX b p 0) from
          h.translationChart_equivFun_add b hp 0 v]
        simp [E, h.expG_zero]
      exact ⟨z, ⟨⟨vX, hvX, hΘX⟩, ⟨vY, hvY, hΘY⟩⟩, rfl⟩
    · rintro ⟨z, ⟨⟨v₁, hv₁, h₁⟩, ⟨v₂, hv₂, h₂⟩⟩, rfl⟩
      have hΘ₂ : Θ v₂ = (F z : G) * h.expG (-sliceX b p 0) := by
        simpa [h.expG_zero] using h₂
      have hE₂ : F z = E v₂ := Subtype.ext (hUD v₂ hv₂ 0 h0 _ (F z).2 hΘ₂).2
      refine ⟨b.equivFun (sliceX b p v₁ + sliceY b p v₂), hcombine v₁ hv₁ v₂ hv₂, ?_⟩
      change ConjugationQuotient.mk H _ _ = ConjugationQuotient.mk H z.1 z.2
      rw [sliceX_equivFun_add b (proj_sliceX b hp v₁) (proj_sliceY b hp v₂)]
      have hEw : E (b.equivFun (sliceX b p v₁ + sliceY b p v₂)) = E v₂ :=
        Subtype.ext (congrArg h.expG (sliceY_equivFun_add b (proj_sliceX b hp v₁)
          (proj_sliceY b hp v₂)))
      change ConjugationQuotient.mk H _ (u₀ * E _) = _
      rw [hEw]
      refine (ConjugationQuotient.mk_eq_mk_iff H).2 ⟨E v₁, ?_, ?_⟩
      · have key := congrArg (· * g₀) h₁
        simpa [Θ, translationChart, D, E, mul_assoc] using key
      · have hFz : E v₂ = u₀⁻¹ * ((E v₁)⁻¹ * z.2 * E v₁) := by
          rw [← hE₂]
          simp only [F, ← h₁, hsymm v₁ hv₁]
        rw [hFz]
        group
  change IsOpen (C '' V)
  rw [himage]
  exact (ConjugationQuotient.isOpenQuotientMap_mk H).isOpenMap _ hO

include hH in
theorem le_comap_of_isExpLieSubgroup (u : H) :
    W ≤ W.comap (LinearMap.id - (h.adjoint (u : G)⁻¹).toLinearMap) := by
  intro Y hY
  rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
  exact W.sub_mem hY (h.adjoint_mem_of_isExpLieSubgroup hH (H.inv_mem u.2) hY)

theorem weylDenominator_eq_mapQ_of_isExpLieSubgroup (u : H) :
    h.weylDenominator W (u : G) =
      LinearMap.det (W.mapQ W _ (h.le_comap_of_isExpLieSubgroup hH u)) :=
  transverseDet_eq W _ _

theorem det_leftJacobian_conjugationChart_eq_weylDenominator (hWp : ∀ z ∈ W, p z = z)
    (u₀ : H) (v : Fin d → ℝ) :
    (leftJacobian b (h.conjugationChart b p u₀) v).det =
      h.weylDenominator W ((u₀ * h.subgroupSliceExp b hpW hH v : H) : G) *
        (leftJacobian b (h.translationChart b p) v).det := by
  rw [h.weylDenominator_eq_mapQ_of_isExpLieSubgroup hH]
  exact h.det_leftJacobian_conjugationChart_of_subgroup b hpW hWp hH u₀ v _

omit [FiniteDimensional ℝ 𝔸] in
/-- In the quotient chart, the descended conjugation map is an open embedding when the
ambient conjugation chart agrees with a local homeomorphism on the parameter box. -/
theorem isOpenEmbedding_conjugate_subgroupOrbitChart (g₀ : G) (u₀ : H) {V : Set (Fin d → ℝ)}
    (hVo : IsOpen V) (e : OpenPartialHomeomorph (Fin d → ℝ) G)
    (hVe : V ⊆ e.source) (he : EqOn e (h.conjugationChart b p u₀) e.source) :
    IsOpenEmbedding
      (fun z : h.subgroupOrbitChart b hpW hH g₀ u₀ '' V => ConjugationQuotient.conjugate H z) := by
  let C := h.subgroupOrbitChart b hpW hH g₀ u₀
  let c : V → (C '' V) := fun v => ⟨C v, mem_image_of_mem _ v.2⟩
  let f : (C '' V) → G := fun z => ConjugationQuotient.conjugate H z
  let m := (Homeomorph.mulLeft g₀⁻¹).trans (Homeomorph.mulRight g₀)
  have hc : Continuous c := ((h.continuous_subgroupOrbitChart b hpW hH g₀ u₀).comp
    continuous_subtype_val).subtype_mk _
  have hcs : Function.Surjective c := by
    rintro ⟨_, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  have hj : IsOpenEmbedding (fun v : V => (⟨v, hVe v.2⟩ : e.source)) :=
    IsOpenEmbedding.of_comp _ e.open_source.isOpenEmbedding_subtypeVal
      hVo.isOpenEmbedding_subtypeVal
  have hcomp : f ∘ c = m ∘ e.source.domRestrict e ∘ (fun v : V => ⟨v, hVe v.2⟩) := by
    funext v
    change ConjugationQuotient.conjugate H (C v) = g₀⁻¹ * e v * g₀
    rw [h.conjugate_subgroupOrbitChart b hpW hH, he (hVe v.2)]
  have hf : IsOpenEmbedding (f ∘ c) := by
    rw [hcomp]
    exact m.isOpenEmbedding.comp (e.isOpenEmbedding_restrict.comp hj)
  refine .of_continuous_injective_isOpenMap
    ((ConjugationQuotient.continuous_conjugate H).comp continuous_subtype_val) ?_ ?_
  · intro x y hxy
    obtain ⟨v, rfl⟩ := hcs x
    obtain ⟨w, rfl⟩ := hcs y
    exact congrArg c (hf.injective hxy)
  · intro U hU
    have hIm : (f ∘ c) '' (c ⁻¹' U) = f '' U := by
      rw [image_comp, hcs.image_preimage]
    rw [← hIm]
    exact hf.isOpenMap _ (hU.preimage hc)

include b hpW hH in
/-- Near a point with nonzero transverse denominator, conjugation on the quotient
restricts to an open embedding on an open neighbourhood of that point. -/
theorem exists_isOpenEmbedding_conjugate (hWp : ∀ z ∈ W, p z = z) (g₀ : G) (u₀ : H)
    (hu₀ : h.weylDenominator W (u₀ : G) ≠ 0) :
    ∃ S : Set (ConjugationQuotient H), ConjugationQuotient.mk H g₀ u₀ ∈ S ∧ IsOpen S ∧
      IsOpenEmbedding (fun z : S => ConjugationQuotient.conjugate H z) := by
  have hp : ∀ z, p (p z) = p z := fun z => hWp _ (hpW z)
  have hΘ₀ := h.det_leftJacobian_translationChart_zero b hp
  have hΨ₀ : (leftJacobian b (h.conjugationChart b p u₀) 0).det ≠ 0 := by
    rw [h.det_leftJacobian_conjugationChart_eq_weylDenominator b hpW hH hWp,
      h.subgroupSliceExp_zero b hpW hH, mul_one]
    exact mul_ne_zero hu₀ hΘ₀
  obtain ⟨eΘ, h0Θ, hΘ⟩ := h.exists_openPartialHomeomorph_of_det_ne_zero b
    (h.contDiff_val_translationChart b p) hΘ₀
  obtain ⟨eΨ, h0Ψ, hΨ⟩ := h.exists_openPartialHomeomorph_of_det_ne_zero b
    (h.contDiff_val_conjugationChart b p u₀) hΨ₀
  have hU := (eΘ.open_source.inter eΨ.open_source).mem_nhds ⟨h0Θ, h0Ψ⟩
  have hinj := (eΘ.injOn.mono (inter_subset_left (t := eΨ.source))).congr
    (hΘ.mono inter_subset_left)
  obtain ⟨r, r₀, hr, hrr, hbox, hUD⟩ :=
    h.exists_subgroup_sliceBox_hasUniqueDecomposition b hpW hH hp hWp hU hinj
  have hV : sliceBox b p r r₀ ⊆ eΘ.source ∩ eΨ.source :=
    fun v hv => hbox ⟨hv.1.trans_le hrr, hv.2⟩
  refine ⟨h.subgroupOrbitChart b hpW hH g₀ u₀ '' sliceBox b p r r₀, ?_, ?_, ?_⟩
  · refine ⟨0, ?_, h.subgroupOrbitChart_zero b hpW hH g₀ u₀⟩
    simp [sliceBox, hr, hr.trans_le hrr]
  · exact h.isOpen_subgroupOrbitChart_image b hpW hH hp hr (hr.trans_le hrr) hUD g₀ u₀ eΘ
      (hV.trans inter_subset_left) hΘ
  · exact h.isOpenEmbedding_conjugate_subgroupOrbitChart b hpW hH g₀ u₀
      (isOpen_sliceBox b r r₀) eΨ (hV.trans inter_subset_right) hΨ

end IsExpLieAlgebra

end Langlands.LinearLieGroup
