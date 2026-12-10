import Langlands.Representation.RealReductive.CartanConjugationParameters
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Conjugation of the compact Cartan character formula -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  {𝔱 𝔱' : LieSubalgebra ℝ R.lieAlgebra} {k : G} (h : R.conjSubalgebra k 𝔱 = 𝔱')

local notation "E" => R.cartanConjLieEquiv h
local notation "F" => R.cartanConjForms h
local notation "S" => Subgroup.connectedComponentOfOne G
local notation "B" => R.compactCartanSubgroup 𝔱
local notation "B'" => R.compactCartanSubgroup 𝔱'

include h in
/-- Conjugation identifies the normalizers in the identity component. -/
def compactWeylNormalizerConjEquiv : weylNormalizer S B ≃* weylNormalizer S B' := by
  let f := MulAut.conj k
  have hS : (S).map f.toMonoidHom = S := by
    ext g
    obtain ⟨a, rfl⟩ := f.surjective g
    rw [Subgroup.mem_map_equiv, f.symm_apply_apply]
    exact (mem_connectedComponentOfOne_conj_iff k a).symm
  have hB : (B).map f.toMonoidHom = B' := by
    ext g
    obtain ⟨a, rfl⟩ := f.surjective g
    rw [Subgroup.mem_map_equiv, f.symm_apply_apply]
    exact (R.mem_compactCartanSubgroup_conj_iff h a).symm
  have hN : (weylNormalizer S B).map f.toMonoidHom = weylNormalizer S B' := by
    unfold weylNormalizer
    rw [Subgroup.map_inf _ _ _ f.injective, hS, Subgroup.map_equiv_normalizer_eq B f, hB]
  exact (f.subgroupMap (weylNormalizer S B)).trans (MulEquiv.subgroupCongr hN)

@[simp] theorem coe_compactWeylNormalizerConjEquiv (n : weylNormalizer S B) :
    (R.compactWeylNormalizerConjEquiv h n : G) = k * (n : G) * k⁻¹ :=
  rfl

include h in
private theorem mem_compactCartanCentralizer_conj_iff (a : G) :
    k * a * k⁻¹ ∈ Subgroup.centralizer (B' : Set G) ↔ a ∈ Subgroup.centralizer (B : Set G) := by
  let f := MulAut.conj k
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  change (∀ g ∈ B', g * f a = f a * g) ↔ (∀ g ∈ B, g * a = a * g)
  constructor
  · intro hm b hb
    apply f.injective
    simpa only [map_mul] using hm (f b) ((R.mem_compactCartanSubgroup_conj_iff h b).mpr hb)
  · intro hm b hb
    obtain ⟨b, rfl⟩ := f.surjective b
    simpa only [map_mul] using congrArg f (hm b ((R.mem_compactCartanSubgroup_conj_iff h b).mp hb))

include h in
/-- The compact Weyl quotient is preserved by conjugation of the Cartan subgroup. -/
def compactWeylConjEquiv : R.compactWeylGroup 𝔱 ≃ R.compactWeylGroup 𝔱' := by
  let e := R.compactWeylNormalizerConjEquiv h
  refine Quotient.congr e.toEquiv ?_
  intro n m
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
  change n⁻¹ * m ∈ (weylConjugation S B).ker ↔ (e n)⁻¹ * e m ∈ (weylConjugation S B').ker
  rw [← map_inv e, ← map_mul e, weylConjugation_ker, weylConjugation_ker]
  change ((n⁻¹ * m : weylNormalizer S B) : G) ∈ S ⊓ Subgroup.centralizer (B : Set G) ↔
    (e (n⁻¹ * m) : G) ∈ S ⊓ Subgroup.centralizer (B' : Set G)
  rw [show (e (n⁻¹ * m) : G) = k * ((n⁻¹ * m : weylNormalizer S B) : G) * k⁻¹ from rfl]
  simp only [Subgroup.mem_inf, mem_connectedComponentOfOne_conj_iff,
    R.mem_compactCartanCentralizer_conj_iff h]

@[simp] theorem compactWeylConjEquiv_mk (n : weylNormalizer S B) :
    R.compactWeylConjEquiv h (QuotientGroup.mk n) =
      QuotientGroup.mk (R.compactWeylNormalizerConjEquiv h n) :=
  rfl

include h in
private theorem adjoint_mem_conjCartan_iff (X : R.lieAlgebra) :
    R.adjoint k X ∈ 𝔱' ↔ X ∈ 𝔱 := by
  rw [← h]
  constructor
  · rintro ⟨Y, hY, he⟩
    have hYX : Y = X := (R.adjoint k).injective he
    exact hYX ▸ hY
  · intro hX
    exact ⟨X, hX, rfl⟩

include h in
private theorem preservesCartan_of_conj (g : G)
    (hg : ∀ X ∈ 𝔱', R.adjoint (k * g * k⁻¹) X ∈ 𝔱') :
    ∀ X ∈ 𝔱, R.adjoint g X ∈ 𝔱 := by
  intro X hX
  apply (R.adjoint_mem_conjCartan_iff h _).mp
  rw [← R.adjoint_conjugate_apply k g]
  exact hg _ ((R.adjoint_mem_conjCartan_iff h X).mpr hX)

include h in
private theorem det_adjoint_restrict_conj (g g' : G) (hgg' : g' = k * g * k⁻¹)
    (hg : ∀ X ∈ 𝔱.toSubmodule, R.adjoint g X ∈ 𝔱.toSubmodule)
    (hg' : ∀ X ∈ 𝔱'.toSubmodule, R.adjoint g' X ∈ 𝔱'.toSubmodule) :
    LinearMap.det ((R.adjoint g').toLinearMap.restrict hg') =
      LinearMap.det ((R.adjoint g).toLinearMap.restrict hg) := by
  subst g'
  let e := (E).toLinearEquiv
  have he : (R.adjoint (k * g * k⁻¹)).toLinearMap.restrict hg' =
      e.toLinearMap ∘ₗ (R.adjoint g).toLinearMap.restrict hg ∘ₗ e.symm.toLinearMap := by
    ext X : 1
    obtain ⟨Y, hY⟩ := e.surjective X
    rw [← hY]
    apply Subtype.ext
    change (R.adjoint (k * g * k⁻¹)) (E Y : R.lieAlgebra) =
      (E ⟨R.adjoint g (e.symm (e Y) : 𝔱), hg _ (e.symm (e Y)).property⟩ : R.lieAlgebra)
    rw [e.symm_apply_apply, coe_cartanConjLieEquiv, coe_cartanConjLieEquiv,
      R.adjoint_conjugate_apply]
  rw [he, LinearMap.det_conj]

private theorem weylAct_cartanConjForms (g g' : G) (hgg' : g' = k * g * k⁻¹)
    (hg : ∀ X ∈ 𝔱, R.adjoint g⁻¹ X ∈ 𝔱)
    (hg' : ∀ X ∈ 𝔱', R.adjoint g'⁻¹ X ∈ 𝔱') (lam : 𝔱 →ₗ[ℝ] ℂ) :
    R.weylAct 𝔱' g' hg' (F lam) = F (R.weylAct 𝔱 g hg lam) := by
  subst g'
  ext X
  obtain ⟨Y, hY⟩ := (E).surjective X
  rw [← hY]
  change R.weylAct 𝔱' (k * g * k⁻¹) hg' (F lam) (E Y) = F (R.weylAct 𝔱 g hg lam) (E Y)
  rw [cartanConjForms_apply_cartanConjLieEquiv, weylAct_apply, weylAct_apply]
  have hinv : (k * g * k⁻¹)⁻¹ = k * g⁻¹ * k⁻¹ := ((MulAut.conj k).map_inv g).symm
  have he : (⟨R.adjoint (k * g * k⁻¹)⁻¹ (E Y : R.lieAlgebra), hg' _ (E Y).property⟩ : 𝔱') =
      E ⟨R.adjoint g⁻¹ Y, hg _ Y.property⟩ := by
    apply Subtype.ext
    change R.adjoint (k * g * k⁻¹)⁻¹ (E Y : R.lieAlgebra) =
      (E ⟨R.adjoint g⁻¹ Y, hg _ Y.property⟩ : R.lieAlgebra)
    rw [coe_cartanConjLieEquiv, coe_cartanConjLieEquiv, hinv, R.adjoint_conjugate_apply]
  rw [he, cartanConjForms_apply_cartanConjLieEquiv]

theorem isRegular_conjugate_iff (a g : G) : R.IsRegular (a * g * a⁻¹) ↔ R.IsRegular g := by
  have he : (R.adjoint (a * g * a⁻¹)).toLinearMap = (R.adjoint a).conj (R.adjoint g).toLinearMap := by
    ext X : 1
    obtain ⟨Y, hY⟩ := (R.adjoint a).surjective X
    rw [← hY]
    change R.adjoint (a * g * a⁻¹) (R.adjoint a Y) =
      R.adjoint a (R.adjoint g ((R.adjoint a).symm (R.adjoint a Y)))
    rw [LinearEquiv.symm_apply_apply, R.adjoint_conjugate_apply]
  unfold IsRegular weylDiscriminant weylDiscriminantCoefficients
  rw [he, LinearEquiv.charpoly_conj]

/-- The compact Cartan character formula commutes with conjugation of the Cartan and its
parameter, with the character function pulled back by inverse conjugation. -/
theorem isDiscreteSeriesCharacterFormula_cartanConj {a : R.zeroGroup}
    (ha : R.conjSubalgebra (a : G) 𝔱 = 𝔱') (h𝔱' : 𝔱' ≤ R.realKAlgebra)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Θ : R.zeroGroup → ℂ}
    (hΘ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ) :
    R.IsDiscreteSeriesCharacterFormula 𝔱' (R.cartanConjForms ha lam)
      (fun g => Θ (a⁻¹ * g * a)) := by
  obtain ⟨ξ, d, ζ, hcont, hweyl, hroot, hformula⟩ := hΘ
  let eB := R.compactCartanConjEquiv ha
  let eN := R.compactWeylNormalizerConjEquiv ha
  let eW := R.compactWeylConjEquiv ha
  let eF := R.cartanConjForms ha
  have hpos := R.positiveRootsOfForm_cartanConjForms ha h𝔱' lam
  refine ⟨fun w => (ξ (eW.symm w)).comp eB.symm.toMonoidHom, d ∘ eW.symm,
    fun α => (ζ (eF.symm α)).comp eB.symm.toMonoidHom,
    fun w => (hcont _).comp eB.symm.continuous, ?_, ?_, ?_⟩
  · intro n hn hn'
    let m := eN.symm n
    have hnm : eN m = n := eN.apply_symm_apply n
    have hcoe : (n : G) = (a : G) * (m : G) * (a : G)⁻¹ := by
      rw [← hnm]
      rfl
    have hcoe' : (n : G)⁻¹ = (a : G) * (m : G)⁻¹ * (a : G)⁻¹ :=
      congrArg Inv.inv hcoe |>.trans (((MulAut.conj (a : G)).map_inv (m : G)).symm)
    have hm : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (m : G) X ∈ 𝔱.toSubmodule :=
      R.preservesCartan_of_conj ha m (hcoe ▸ hn)
    have hm' : ∀ X ∈ 𝔱, R.adjoint (m : G)⁻¹ X ∈ 𝔱 :=
      R.preservesCartan_of_conj ha (m : G)⁻¹ (hcoe' ▸ hn')
    have hw : eW.symm (QuotientGroup.mk n) = QuotientGroup.mk m := by
      apply eW.injective
      rw [eW.apply_symm_apply]
      exact (congrArg (fun t : weylNormalizer S B' => QuotientGroup.mk t) hnm).symm
    obtain ⟨hξ, hd⟩ := hweyl m hm hm'
    change R.IsCharacterDifferential 𝔱' ((ξ (eW.symm (QuotientGroup.mk n))).comp eB.symm.toMonoidHom)
      _ ∧ d (eW.symm (QuotientGroup.mk n)) = _
    rw [hw]
    refine ⟨?_, hd.trans (congrArg (fun x : ℝ => (x : ℂ))
      (R.det_adjoint_restrict_conj ha m n hcoe hm hn).symm)⟩
    · have hdiff := R.isCharacterDifferential_cartanConjForms ha hξ
      rw [map_sub, ← R.rho_cartanConjForms ha, ← hpos] at hdiff
      rw [R.weylAct_cartanConjForms ha m n hcoe hm' hn' lam]
      exact hdiff
  · intro β hβ b Y hY
    obtain ⟨α, hα, rfl⟩ := hpos ▸ hβ
    let b₀ := eB.symm b
    have hb : (b : G) = (a : G) * (b₀ : G) * (a : G)⁻¹ := by
      exact congrArg Subtype.val (eB.apply_symm_apply b).symm
    obtain ⟨Z, hZ⟩ := (R.complexAdjoint a).surjective Y
    rw [← hZ] at hY ⊢
    change R.complexAdjoint (b : G) (R.complexAdjoint a Z) =
      ((ζ (eF.symm (eF α)) b₀ : ℂˣ) : ℂ) • R.complexAdjoint a Z
    rw [eF.symm_apply_apply]
    have hY' : R.complexAdjoint a Z ∈ R.rootSpace 𝔱' (eF (-α)) := by
      change R.complexAdjoint a Z ∈ R.rootSpace 𝔱' (-eF α) at hY
      simpa only [map_neg] using hY
    have hZ' := (R.complexAdjoint_mem_rootSpace_conj_iff ha (-α) Z).mp hY'
    rw [hb, R.complexAdjoint_mul_apply, R.complexAdjoint_mul_apply,
      ← R.complexAdjoint_mul_apply (a : G)⁻¹ (a : G), inv_mul_cancel]
    have hone : R.complexAdjoint 1 Z = Z := by rw [map_one]; rfl
    rw [hone, hroot α hα b₀ Z hZ', map_smul]
  · intro g hg hreg
    let b : B' := ⟨g, hg⟩
    let g₀ := a⁻¹ * g * a
    have hb₀ : (g₀ : G) ∈ B := (eB.symm b).property
    have hc : (a : G) * (g₀ : G) * (a : G)⁻¹ = (g : G) := by
      change (a : G) * ((a : G)⁻¹ * (g : G) * (a : G)) * (a : G)⁻¹ = (g : G)
      group
    have hr := (R.isRegular_conjugate_iff (a : G) (g₀ : G)).mp (hc ▸ hreg)
    have hbmap : eB.symm.toMonoidHom b = (⟨(g₀ : G), hb₀⟩ : B) := by
      apply Subtype.ext
      exact R.coe_compactCartanConjEquiv_symm ha b
    have hf := hformula g₀ hb₀ hr
    rw [← finsum_comp_equiv eW.symm] at hf
    rw [hpos, finprod_mem_image eF.injective.injOn]
    simpa only [eF.symm_apply_apply, MonoidHom.comp_apply, Function.comp_apply, ← hbmap] using hf

end Langlands.RealReductive.RealReductiveGroup
