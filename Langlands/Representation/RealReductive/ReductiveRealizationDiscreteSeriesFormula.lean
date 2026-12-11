import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.ReductiveRealizationCartanParameters
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # The discrete-series character formula under an equivalence of linear realizations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup A G) (S : RealReductiveGroup A H)
  (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)

theorem mem_zeroGroup_toUnitsEquiv_iff (g : G) : e g ∈ S.zeroGroup ↔ g ∈ R.zeroGroup := by
  rw [mem_zeroGroup, mem_zeroGroup]
  constructor
  · intro hg χ hχ
    have h := hg (χ.comp e.symm.toMonoidHom) (hχ.comp e.symm.continuous)
    change χ (e.symm (e g)) ^ 2 = 1 at h
    rwa [e.symm_apply_apply] at h
  · intro hg χ hχ
    exact hg (χ.comp e.toMonoidHom) (hχ.comp e.continuous)

/-- A topological group equivalence identifies the norm-one subgroups. -/
def zeroGroupEquivOfToUnitsEquiv : R.zeroGroup ≃ₜ* S.zeroGroup where
  toFun g := ⟨e g, (R.mem_zeroGroup_toUnitsEquiv_iff S e g).mpr g.property⟩
  invFun h := ⟨e.symm h, (R.mem_zeroGroup_toUnitsEquiv_iff S e (e.symm h)).mp
    (by simpa only [e.apply_symm_apply] using h.property)⟩
  left_inv g := Subtype.ext (e.symm_apply_apply g)
  right_inv h := Subtype.ext (e.apply_symm_apply h)
  map_mul' g h := Subtype.ext (map_mul e g.val h.val)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_zeroGroupEquivOfToUnitsEquiv (g : R.zeroGroup) :
    ((R.zeroGroupEquivOfToUnitsEquiv S e g) : H) = e g :=
  rfl

include he in
theorem isRegular_toUnitsEquiv_iff (g : G) : S.IsRegular (e g) ↔ R.IsRegular g := by
  unfold IsRegular
  rw [R.weylDiscriminant_toUnitsEquiv S e he]

variable (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

local notation "l" => R.lieAlgEquivOfToUnitsEquiv e S he
local notation "j" => R.complexLieAlgEquivOfToUnitsEquiv S e he
local notation "𝔱'" => R.subalgebraOfToUnitsEquiv S e he 𝔱
local notation "b" => R.subalgebraEquivOfToUnitsEquiv S e he 𝔱
local notation "F" => R.cartanFormEquivOfToUnitsEquiv S e he 𝔱
local notation "I" => Subgroup.connectedComponentOfOne G
local notation "I'" => Subgroup.connectedComponentOfOne H
local notation "B" => R.compactCartanSubgroup 𝔱
local notation "B'" => S.compactCartanSubgroup 𝔱'
local notation "N" => weylNormalizer I B
local notation "N'" => weylNormalizer I' B'

private theorem mem_identityComponent_toUnitsEquiv_iff (g : G) : e g ∈ I' ↔ g ∈ I := by
  let eI := identityComponentEquivOfContinuousMulEquiv e
  refine ⟨fun h => ?_, fun h => (eI ⟨g, h⟩).property⟩
  obtain ⟨x, hx⟩ := eI.surjective ⟨e g, h⟩
  have hg : (x : G) = g := e.injective (congrArg Subtype.val hx)
  exact hg ▸ x.property

/-- The equivalence on compact Cartans identifies their normalizers in the identity components. -/
def compactWeylNormalizerEquivOfToUnitsEquiv : N ≃* N' := by
  let f := e.toMulEquiv
  have hI : (I).map f.toMonoidHom = I' := by
    ext g
    obtain ⟨a, rfl⟩ := f.surjective g
    rw [Subgroup.mem_map_equiv, f.symm_apply_apply]
    exact (mem_identityComponent_toUnitsEquiv_iff e a).symm
  have hB : (B).map f.toMonoidHom = B' := by
    ext g
    obtain ⟨a, rfl⟩ := f.surjective g
    rw [Subgroup.mem_map_equiv, f.symm_apply_apply]
    exact (R.mem_compactCartanSubgroup_toUnitsEquiv_iff S e he 𝔱 a).symm
  have hN : (N).map f.toMonoidHom = N' := by
    unfold weylNormalizer
    rw [Subgroup.map_inf _ _ _ f.injective, hI, Subgroup.map_equiv_normalizer_eq B f, hB]
  exact (f.subgroupMap N).trans (MulEquiv.subgroupCongr hN)

local notation "eN" => R.compactWeylNormalizerEquivOfToUnitsEquiv S e he 𝔱

@[simp] theorem coe_compactWeylNormalizerEquivOfToUnitsEquiv (n : N) : (eN n : H) = e n := rfl

include he in
private theorem mem_compactCartanCentralizer_toUnitsEquiv_iff (a : G) :
    e a ∈ Subgroup.centralizer (B' : Set H) ↔ a ∈ Subgroup.centralizer (B : Set G) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  change (∀ g ∈ B', g * e a = e a * g) ↔ (∀ g ∈ B, g * a = a * g)
  constructor
  · intro hm x hx
    apply e.injective
    simpa only [map_mul] using hm (e x)
      ((R.mem_compactCartanSubgroup_toUnitsEquiv_iff S e he 𝔱 x).mpr hx)
  · intro hm x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    simpa only [map_mul] using congrArg e (hm y
      ((R.mem_compactCartanSubgroup_toUnitsEquiv_iff S e he 𝔱 y).mp hx))

/-- The equivalence of normalizers descends to an equivalence of compact Weyl groups. -/
def compactWeylEquivOfToUnitsEquiv : R.compactWeylGroup 𝔱 ≃* S.compactWeylGroup 𝔱' :=
  QuotientGroup.congr (weylConjugation I B).ker (weylConjugation I' B').ker (eN) (by
    ext n
    obtain ⟨m, rfl⟩ := (eN).surjective n
    rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, (eN).symm_apply_apply,
      weylConjugation_ker, weylConjugation_ker]
    change (m : G) ∈ I ⊓ Subgroup.centralizer (B : Set G) ↔
      e (m : G) ∈ I' ⊓ Subgroup.centralizer (B' : Set H)
    simp only [Subgroup.mem_inf, mem_identityComponent_toUnitsEquiv_iff e,
      R.mem_compactCartanCentralizer_toUnitsEquiv_iff S e he 𝔱])

local notation "eW" => R.compactWeylEquivOfToUnitsEquiv S e he 𝔱

@[simp] theorem compactWeylEquivOfToUnitsEquiv_mk (n : N) :
    eW (QuotientGroup.mk n) = QuotientGroup.mk (eN n) :=
  rfl

include he in
private theorem mem_imageCartan_iff (X : R.lieAlgebra) : l X ∈ 𝔱' ↔ X ∈ 𝔱 := by
  constructor
  · rintro ⟨Y, hY, hYX⟩
    exact (l).injective hYX ▸ hY
  · intro hX
    exact ⟨X, hX, rfl⟩

include he in
private theorem preservesCartan_of_toUnitsEquiv (g : G)
    (hg : ∀ X ∈ 𝔱', S.adjoint (e g) X ∈ 𝔱') :
    ∀ X ∈ 𝔱, R.adjoint g X ∈ 𝔱 := by
  intro X hX
  apply (R.mem_imageCartan_iff S e he 𝔱 _).mp
  rw [R.lieAlgEquivOfToUnitsEquiv_adjoint e S he]
  exact hg _ ((R.mem_imageCartan_iff S e he 𝔱 X).mpr hX)

include he in
private theorem det_adjoint_restrict_toUnitsEquiv (g : G)
    (hg : ∀ X ∈ 𝔱.toSubmodule, R.adjoint g X ∈ 𝔱.toSubmodule)
    (hg' : ∀ X ∈ (𝔱').toSubmodule, S.adjoint (e g) X ∈ (𝔱').toSubmodule) :
    LinearMap.det ((S.adjoint (e g)).toLinearMap.restrict hg') =
      LinearMap.det ((R.adjoint g).toLinearMap.restrict hg) := by
  let E := (b).toLinearEquiv
  have hconj : (S.adjoint (e g)).toLinearMap.restrict hg' =
      E.toLinearMap ∘ₗ (R.adjoint g).toLinearMap.restrict hg ∘ₗ E.symm.toLinearMap := by
    ext X : 1
    obtain ⟨Y, hY⟩ := E.surjective X
    rw [← hY]
    apply Subtype.ext
    change S.adjoint (e g) (E Y : S.lieAlgebra) =
      l (R.adjoint g (E.symm (E Y) : R.lieAlgebra))
    rw [E.symm_apply_apply]
    exact (R.lieAlgEquivOfToUnitsEquiv_adjoint e S he g Y).symm
  rw [hconj, LinearMap.det_conj]

include he in
private theorem weylAct_cartanFormEquivOfToUnitsEquiv (g : G)
    (hg : ∀ X ∈ 𝔱, R.adjoint g⁻¹ X ∈ 𝔱)
    (hg' : ∀ X ∈ 𝔱', S.adjoint (e g)⁻¹ X ∈ 𝔱') (lam : 𝔱 →ₗ[ℝ] ℂ) :
    S.weylAct 𝔱' (e g) hg' (F lam) = F (R.weylAct 𝔱 g hg lam) := by
  ext X
  obtain ⟨Y, hY⟩ := (b).surjective X
  rw [← hY]
  change S.weylAct 𝔱' (e g) hg' (F lam) (b Y) = F (R.weylAct 𝔱 g hg lam) (b Y)
  rw [cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv, weylAct_apply, weylAct_apply]
  have h : (⟨S.adjoint (e g)⁻¹ (b Y : S.lieAlgebra), hg' _ (b Y).property⟩ : 𝔱') =
      b ⟨R.adjoint g⁻¹ Y, hg _ Y.property⟩ := by
    apply Subtype.ext
    change S.adjoint (e g)⁻¹ (l Y) = l (R.adjoint g⁻¹ Y)
    rw [← map_inv e]
    exact (R.lieAlgEquivOfToUnitsEquiv_adjoint e S he g⁻¹ Y).symm
  rw [h, cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv]

include he in
private theorem finrank_pSpace_toUnitsEquiv (hD : R.dagger = S.dagger) :
    Module.finrank ℝ S.pSpace = Module.finrank ℝ R.pSpace := by
  let E := (l).toLinearEquiv
  have hP : R.pSpace.map E.toLinearMap = S.pSpace := by
    ext Y
    obtain ⟨X, rfl⟩ := E.surjective Y
    rw [Submodule.mem_map_equiv, E.symm_apply_apply, mem_pSpace, mem_pSpace, ← hD]
    rfl
  rw [← hP, LinearEquiv.finrank_map_eq]

/-- The compact Cartan character formula is transported by an equivalence preserving the
realizations and their daggers. -/
theorem isDiscreteSeriesCharacterFormula_toUnitsEquiv (hD : R.dagger = S.dagger)
    (h𝔱 : R.IsCompactCartan 𝔱) {lam : 𝔱 →ₗ[ℝ] ℂ} {Θ : R.zeroGroup → ℂ}
    (hΘ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ) :
    S.IsDiscreteSeriesCharacterFormula 𝔱' (F lam) (Θ ∘ (R.zeroGroupEquivOfToUnitsEquiv S e).symm) := by
  obtain ⟨ξ, d, ζ, hcont, hweyl, hroot, hformula⟩ := hΘ
  let eB := R.compactCartanEquivOfToUnitsEquiv S e he 𝔱
  let eZ := R.zeroGroupEquivOfToUnitsEquiv S e
  have hpos := R.positiveRootsOfForm_cartanFormEquivOfToUnitsEquiv S e he 𝔱 h𝔱.1 lam
  refine ⟨fun w => (ξ ((eW).symm w)).comp eB.symm.toMonoidHom, d ∘ (eW).symm,
    fun α => (ζ ((F).symm α)).comp eB.symm.toMonoidHom,
    fun w => (hcont _).comp eB.symm.continuous, ?_, ?_, ?_⟩
  · intro n hn hn'
    obtain ⟨m, rfl⟩ := (eN).surjective n
    change ∀ X ∈ (𝔱').toSubmodule, S.adjoint (e (m : G)) X ∈ (𝔱').toSubmodule at hn
    change ∀ X ∈ 𝔱', S.adjoint (e (m : G))⁻¹ X ∈ 𝔱' at hn'
    have hm := R.preservesCartan_of_toUnitsEquiv S e he 𝔱 m hn
    have hm' := R.preservesCartan_of_toUnitsEquiv S e he 𝔱 (m : G)⁻¹
      (by simpa only [map_inv e] using hn')
    obtain ⟨hξ, hd⟩ := hweyl m hm hm'
    have hw : (eW).symm (QuotientGroup.mk (eN m)) = QuotientGroup.mk m :=
      (eW).symm_apply_apply (QuotientGroup.mk m)
    change S.IsCharacterDifferential 𝔱'
      ((ξ ((eW).symm (QuotientGroup.mk (eN m)))).comp eB.symm.toMonoidHom)
        (S.weylAct 𝔱' (e (m : G)) hn' (F lam) - rho (S.positiveRootsOfForm 𝔱' (F lam))) ∧
      d ((eW).symm (QuotientGroup.mk (eN m))) = _
    rw [hw]
    refine ⟨?_, hd.trans (congrArg (fun x : ℝ => (x : ℂ))
      (R.det_adjoint_restrict_toUnitsEquiv S e he 𝔱 m hm hn).symm)⟩
    have hdiff := R.isCharacterDifferential_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hξ
    rw [map_sub, ← R.rho_cartanFormEquivOfToUnitsEquiv S e he 𝔱, ← hpos] at hdiff
    rw [R.weylAct_cartanFormEquivOfToUnitsEquiv S e he 𝔱 m hm' hn' lam]
    exact hdiff
  · intro β hβ x Y hY
    obtain ⟨α, hα, rfl⟩ := hpos ▸ hβ
    obtain ⟨y, rfl⟩ := eB.surjective x
    obtain ⟨Z, rfl⟩ := (j).surjective Y
    change S.complexAdjoint (e (y : G)) (j Z) =
      ((ζ ((F).symm (F α)) (eB.symm (eB y)) : ℂˣ) : ℂ) • j Z
    rw [(F).symm_apply_apply, eB.symm_apply_apply, ← R.complexLieAlgEquivOfToUnitsEquiv_adjoint S e he]
    change j Z ∈ S.rootSpace 𝔱' (-F α) at hY
    have hZ := (R.mem_rootSpace_complexLieAlgEquivOfToUnitsEquiv_iff S e he 𝔱 (-α) Z).mp
      (by simpa only [map_neg] using hY)
    rw [hroot α hα y Z hZ, map_smul]
  · intro g hg hreg
    obtain ⟨g₀, rfl⟩ := eZ.surjective g
    have hg₀ := (R.mem_compactCartanSubgroup_toUnitsEquiv_iff S e he 𝔱 (g₀ : G)).mp hg
    have hr := (R.isRegular_toUnitsEquiv_iff S e he (g₀ : G)).mp hreg
    have hsplit := R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱
    have hsplit' := S.lieSplitComponent_eq_bot_of_isCompactCartan
      (R.isCompactCartan_subalgebraOfToUnitsEquiv S e he 𝔱 hD h𝔱)
    have hb : (⟨(eZ g₀ : H), hg⟩ : B') = eB ⟨(g₀ : G), hg₀⟩ := rfl
    have hb' : eB.symm.toMonoidHom (eB ⟨(g₀ : G), hg₀⟩) = (⟨(g₀ : G), hg₀⟩ : B) :=
      eB.symm_apply_apply _
    have hz : (R.zeroGroupEquivOfToUnitsEquiv S e).symm (eZ g₀) = g₀ :=
      eZ.symm_apply_apply g₀
    have hW (w : S.compactWeylGroup 𝔱') : (eW).symm.toEquiv w = (eW).symm w := rfl
    have hf := hformula g₀ hg₀ hr
    rw [hsplit, finrank_bot, ← finsum_comp_equiv (eW).symm.toEquiv] at hf
    rw [hpos, finprod_mem_image (F).injective.injOn, hsplit', finrank_bot,
      R.finrank_pSpace_toUnitsEquiv S e he hD]
    simpa only [hb, hb', hz, hW, (F).symm_apply_apply, MonoidHom.comp_apply,
      Function.comp_apply] using hf

end Langlands.RealReductive.RealReductiveGroup
