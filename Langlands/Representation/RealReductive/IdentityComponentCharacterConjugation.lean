import Langlands.Representation.RealReductive.IdentityComponentParameterConjugation
import Langlands.Representation.RealReductive.FullSliceRegularCharacter

/-! # The discrete-series Cartan formula under ambient conjugation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "S" => R.identityComponent

/-- Ambient conjugation acts on the full norm-one slice of the identity component. -/
def identityComponentConjZeroGroup (a : G) (h₀ : (S).zeroGroup = ⊤) :
    (S).zeroGroup ≃ₜ* (S).zeroGroup :=
  ((S).fullSliceEquiv h₀).trans ((identityComponentConj a).trans ((S).fullSliceEquiv h₀).symm)

@[simp] theorem coe_identityComponentConjZeroGroup (a : G) (h₀ : (S).zeroGroup = ⊤)
    (g : (S).zeroGroup) :
    (R.identityComponentConjZeroGroup a h₀ g : H) = identityComponentConj a (g : H) :=
  rfl

theorem isRegular_identityComponentConj_iff (a : G) (g : H) :
    (S).IsRegular (identityComponentConj a g) ↔ (S).IsRegular g := by
  let e := (R.identityComponentAdjoint a).toLinearEquiv
  have he : ((S).adjoint (identityComponentConj a g)).toLinearMap =
      e.conj ((S).adjoint g).toLinearMap := by
    ext X : 1
    obtain ⟨Y, rfl⟩ := e.surjective X
    change (S).adjoint (identityComponentConj a g) (e Y) = e ((S).adjoint g (e.symm (e Y)))
    rw [e.symm_apply_apply]
    exact R.identityComponentAdjoint_conjugate_apply a g Y
  unfold IsRegular weylDiscriminant weylDiscriminantCoefficients
  rw [he, LinearEquiv.charpoly_conj]

private def identityComponentWeylNormalizerConjEquiv (a : G) (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) :
    weylNormalizer (Subgroup.connectedComponentOfOne H) ((S).compactCartanSubgroup 𝔱) ≃*
      weylNormalizer (Subgroup.connectedComponentOfOne H)
        ((S).compactCartanSubgroup (R.identityComponentConjCartan a 𝔱)) := by
  let e := (identityComponentConj a).toMulEquiv
  let C := Subgroup.connectedComponentOfOne H
  let B := (S).compactCartanSubgroup 𝔱
  let B' := (S).compactCartanSubgroup (R.identityComponentConjCartan a 𝔱)
  have hC : C.map e.toMonoidHom = C := by
    ext g
    obtain ⟨x, rfl⟩ := e.surjective g
    rw [Subgroup.mem_map_equiv, e.symm_apply_apply]
    exact iff_of_true (mem_connectedComponentOfOne_identityComponent x)
      (mem_connectedComponentOfOne_identityComponent (e x))
  have hB : B.map e.toMonoidHom = B' := by
    ext g
    obtain ⟨x, rfl⟩ := e.surjective g
    rw [Subgroup.mem_map_equiv, e.symm_apply_apply]
    exact (R.identityComponentConj_mem_compactCartanSubgroup_iff a 𝔱 x).symm
  have hN : (weylNormalizer C B).map e.toMonoidHom = weylNormalizer C B' := by
    unfold weylNormalizer
    rw [Subgroup.map_inf C (Subgroup.normalizer (B : Set H)) e.toMonoidHom e.injective, hC,
      Subgroup.map_equiv_normalizer_eq B e, hB]
  exact (e.subgroupMap (weylNormalizer C B)).trans (MulEquiv.subgroupCongr hN)

private theorem identityComponentConj_mem_cartanCentralizer_iff (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (g : H) :
    identityComponentConj a g ∈ Subgroup.centralizer
      ((S).compactCartanSubgroup (R.identityComponentConjCartan a 𝔱) : Set H) ↔
      g ∈ Subgroup.centralizer ((S).compactCartanSubgroup 𝔱 : Set H) := by
  let e := identityComponentConj a
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hg b hb
    apply e.injective
    simpa only [map_mul] using hg (e b)
      ((R.identityComponentConj_mem_compactCartanSubgroup_iff a 𝔱 b).mpr hb)
  · intro hg b hb
    obtain ⟨b₀, rfl⟩ := e.surjective b
    simpa only [map_mul] using congrArg e
      (hg b₀ ((R.identityComponentConj_mem_compactCartanSubgroup_iff a 𝔱 b₀).mp hb))

private def identityComponentCompactWeylConjEquiv (a : G) (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) :
    (S).compactWeylGroup 𝔱 ≃ (S).compactWeylGroup (R.identityComponentConjCartan a 𝔱) := by
  let e := R.identityComponentWeylNormalizerConjEquiv a 𝔱
  refine Quotient.congr e.toEquiv ?_
  intro n m
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
  change n⁻¹ * m ∈ _ ↔ (e n)⁻¹ * e m ∈ _
  rw [← map_inv e, ← map_mul e, weylConjugation_ker, weylConjugation_ker]
  change ((n⁻¹ * m : weylNormalizer _ _) : H) ∈ Subgroup.connectedComponentOfOne H ⊓
      Subgroup.centralizer ((S).compactCartanSubgroup 𝔱 : Set H) ↔
    identityComponentConj a ((n⁻¹ * m : weylNormalizer _ _) : H) ∈
      Subgroup.connectedComponentOfOne H ⊓ Subgroup.centralizer
        ((S).compactCartanSubgroup (R.identityComponentConjCartan a 𝔱) : Set H)
  simp only [Subgroup.mem_inf, mem_connectedComponentOfOne_identityComponent, true_and,
    R.identityComponentConj_mem_cartanCentralizer_iff a 𝔱]

private theorem identityComponentCompactWeylConjEquiv_mk (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra)
    (n : weylNormalizer (Subgroup.connectedComponentOfOne H) ((S).compactCartanSubgroup 𝔱)) :
    R.identityComponentCompactWeylConjEquiv a 𝔱 (QuotientGroup.mk n) =
      QuotientGroup.mk (R.identityComponentWeylNormalizerConjEquiv a 𝔱 n) :=
  rfl

private theorem adjoint_mem_identityComponentConjCartan_iff (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (X : (S).lieAlgebra) :
    R.identityComponentAdjoint a X ∈ R.identityComponentConjCartan a 𝔱 ↔ X ∈ 𝔱 := by
  constructor
  · rintro ⟨Y, hY, he⟩
    exact (R.identityComponentAdjoint a).injective he ▸ hY
  · exact fun hX => ⟨X, hX, rfl⟩

private theorem preservesCartan_of_identityComponentConj (a : G) (𝔱 : LieSubalgebra ℝ (S).lieAlgebra)
    (g : H) (hg : ∀ X ∈ R.identityComponentConjCartan a 𝔱,
      (S).adjoint (identityComponentConj a g) X ∈ R.identityComponentConjCartan a 𝔱) :
    ∀ X ∈ 𝔱, (S).adjoint g X ∈ 𝔱 := by
  intro X hX
  apply (R.adjoint_mem_identityComponentConjCartan_iff a 𝔱 _).mp
  rw [← R.identityComponentAdjoint_conjugate_apply]
  exact hg _ ((R.adjoint_mem_identityComponentConjCartan_iff a 𝔱 X).mpr hX)

private theorem det_adjoint_restrict_identityComponentConj (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (g : H)
    (hg : ∀ X ∈ 𝔱.toSubmodule, (S).adjoint g X ∈ 𝔱.toSubmodule)
    (hg' : ∀ X ∈ (R.identityComponentConjCartan a 𝔱).toSubmodule,
      (S).adjoint (identityComponentConj a g) X ∈ (R.identityComponentConjCartan a 𝔱).toSubmodule) :
    LinearMap.det (((S).adjoint (identityComponentConj a g)).toLinearMap.restrict hg') =
      LinearMap.det (((S).adjoint g).toLinearMap.restrict hg) := by
  let e := (R.identityComponentCartanConjEquiv a 𝔱).toLinearEquiv
  have he : ((S).adjoint (identityComponentConj a g)).toLinearMap.restrict hg' =
      e.toLinearMap ∘ₗ ((S).adjoint g).toLinearMap.restrict hg ∘ₗ e.symm.toLinearMap := by
    ext X : 1
    obtain ⟨Y, rfl⟩ := e.surjective X
    apply Subtype.ext
    change (S).adjoint (identityComponentConj a g) (R.identityComponentAdjoint a Y) =
      R.identityComponentAdjoint a ((S).adjoint g (e.symm (e Y) : 𝔱))
    rw [e.symm_apply_apply, R.identityComponentAdjoint_conjugate_apply]
  rw [he, LinearMap.det_conj]

private theorem weylAct_identityComponentCartanConjForms (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (g : H)
    (hg : ∀ X ∈ 𝔱, (S).adjoint g⁻¹ X ∈ 𝔱)
    (hg' : ∀ X ∈ R.identityComponentConjCartan a 𝔱,
      (S).adjoint (identityComponentConj a g)⁻¹ X ∈ R.identityComponentConjCartan a 𝔱)
    (lam : 𝔱 →ₗ[ℝ] ℂ) :
    (S).weylAct (R.identityComponentConjCartan a 𝔱) (identityComponentConj a g) hg'
        (R.identityComponentCartanConjForms a 𝔱 lam) =
      R.identityComponentCartanConjForms a 𝔱 ((S).weylAct 𝔱 g hg lam) := by
  let e := R.identityComponentCartanConjEquiv a 𝔱
  let F := R.identityComponentCartanConjForms a 𝔱
  ext X
  obtain ⟨Y, rfl⟩ := e.surjective X
  change (S).weylAct _ (identityComponentConj a g) hg' (F lam) (e Y) = F ((S).weylAct _ g hg lam) (e Y)
  rw [R.identityComponentCartanConjForms_apply, weylAct_apply, weylAct_apply]
  have he : (⟨(S).adjoint (identityComponentConj a g)⁻¹ (e Y : (S).lieAlgebra),
      hg' _ (e Y).property⟩ : R.identityComponentConjCartan a 𝔱) =
      e ⟨(S).adjoint g⁻¹ Y, hg _ Y.property⟩ := by
    apply Subtype.ext
    change (S).adjoint (identityComponentConj a g)⁻¹ (R.identityComponentAdjoint a Y) =
      R.identityComponentAdjoint a ((S).adjoint g⁻¹ Y)
    rw [← map_inv (identityComponentConj a), R.identityComponentAdjoint_conjugate_apply]
  rw [he, R.identityComponentCartanConjForms_apply]

/-- The discrete-series Cartan formula transports its forms by adjoint conjugation
and its character function by inverse group conjugation. -/
theorem isDiscreteSeriesCharacterFormula_identityComponentConj (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ha : a ∈ R.maximalCompact)
    (ht : (S).IsCompactCartan 𝔱) (h₀ : (S).zeroGroup = ⊤)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Θ : (S).zeroGroup → ℂ}
    (hΘ : (S).IsDiscreteSeriesCharacterFormula 𝔱 lam Θ) :
    (S).IsDiscreteSeriesCharacterFormula (R.identityComponentConjCartan a 𝔱)
      (R.identityComponentCartanConjForms a 𝔱 lam)
      (Θ ∘ (R.identityComponentConjZeroGroup a h₀).symm) := by
  obtain ⟨ξ, d, ζ, hcont, hweyl, hroot, hformula⟩ := hΘ
  let eB := R.identityComponentCompactCartanConjEquiv a 𝔱
  let eN := R.identityComponentWeylNormalizerConjEquiv a 𝔱
  let eW := R.identityComponentCompactWeylConjEquiv a 𝔱
  let eF := R.identityComponentCartanConjForms a 𝔱
  let eG := R.identityComponentConjZeroGroup a h₀
  let T := R.identityComponentConjCartan a 𝔱
  have hpos := R.positiveRootsOfForm_identityComponentCartanConjForms a 𝔱 ha ht lam
  refine ⟨fun w => (ξ (eW.symm w)).comp eB.symm.toMonoidHom, d ∘ eW.symm,
    fun α => (ζ (eF.symm α)).comp eB.symm.toMonoidHom,
    fun w => (hcont _).comp eB.symm.continuous, ?_, ?_, ?_⟩
  · intro n hn hn'
    obtain ⟨m, rfl⟩ := eN.surjective n
    change ∀ X ∈ T, (S).adjoint (identityComponentConj a (m : H)) X ∈ T at hn
    change ∀ X ∈ T, (S).adjoint (identityComponentConj a (m : H))⁻¹ X ∈ T at hn'
    have hm := R.preservesCartan_of_identityComponentConj a 𝔱 (m : H) hn
    have hm' := R.preservesCartan_of_identityComponentConj a 𝔱 (m : H)⁻¹
      (by simpa only [map_inv] using hn')
    obtain ⟨hξ, hd⟩ := hweyl m hm hm'
    have hw : eW (QuotientGroup.mk m) = QuotientGroup.mk (eN m) :=
      R.identityComponentCompactWeylConjEquiv_mk a 𝔱 m
    change (S).IsCharacterDifferential T
      ((ξ (eW.symm (QuotientGroup.mk (eN m)))).comp eB.symm.toMonoidHom) _ ∧
      d (eW.symm (QuotientGroup.mk (eN m))) = _
    rw [← hw, eW.symm_apply_apply]
    refine ⟨?_, hd.trans (congrArg (fun x : ℝ => (x : ℂ))
      (R.det_adjoint_restrict_identityComponentConj a 𝔱 (m : H) hm hn).symm)⟩
    have hdiff := R.isCharacterDifferential_identityComponentCartanConjForms a 𝔱 hξ
    rw [map_sub, ← R.rho_identityComponentCartanConjForms, ← hpos] at hdiff
    change (S).IsCharacterDifferential T _
      ((S).weylAct T (identityComponentConj a (m : H)) hn' (eF lam) - rho ((S).positiveRootsOfForm T (eF lam)))
    rw [R.weylAct_identityComponentCartanConjForms a 𝔱 (m : H) hm' hn' lam]
    exact hdiff
  · intro β hβ b Y hY
    obtain ⟨α, hα, rfl⟩ := hpos ▸ hβ
    obtain ⟨b₀, rfl⟩ := eB.surjective b
    obtain ⟨Z, rfl⟩ := (R.identityComponentComplexAdjoint a).surjective Y
    change R.identityComponentComplexAdjoint a Z ∈ (S).rootSpace T (-eF α) at hY
    have hZ := (R.identityComponentComplexAdjoint_mem_rootSpace_iff a 𝔱 (-α) Z).mp
      (by simpa only [map_neg] using hY)
    change (S).complexAdjoint (identityComponentConj a (b₀ : H)) (R.identityComponentComplexAdjoint a Z) =
      ((ζ (eF.symm (eF α)) (eB.symm (eB b₀)) : ℂˣ) : ℂ) • R.identityComponentComplexAdjoint a Z
    rw [eF.symm_apply_apply, eB.symm_apply_apply, R.identityComponentComplexAdjoint_conjugate_apply,
      hroot α hα b₀ Z hZ, map_smul]
  · intro g hg hreg
    obtain ⟨g₀, rfl⟩ := eG.surjective g
    have hb₀ : (g₀ : H) ∈ (S).compactCartanSubgroup 𝔱 :=
      (R.identityComponentConj_mem_compactCartanSubgroup_iff a 𝔱 g₀).mp hg
    have hreg₀ : (S).IsRegular (g₀ : H) := (R.isRegular_identityComponentConj_iff a g₀).mp hreg
    have hbmap : eB ⟨g₀, hb₀⟩ = ⟨(eG g₀ : H), hg⟩ := Subtype.ext rfl
    have hGcancel : (R.identityComponentConjZeroGroup a h₀).symm (eG g₀) = g₀ :=
      eG.symm_apply_apply g₀
    have hBcancel : eB.symm.toMonoidHom (eB ⟨g₀, hb₀⟩) = ⟨g₀, hb₀⟩ :=
      eB.symm_apply_apply ⟨g₀, hb₀⟩
    have hf := hformula g₀ hb₀ hreg₀
    rw [← finsum_comp_equiv eW.symm] at hf
    rw [hpos, finprod_mem_image eF.injective.injOn, ← hbmap]
    simpa only [Function.comp_apply, MonoidHom.comp_apply, hGcancel, hBcancel,
      eF.symm_apply_apply] using hf

end Langlands.RealReductive.RealReductiveGroup
