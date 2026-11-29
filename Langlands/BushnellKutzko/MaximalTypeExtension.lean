import Langlands.AllField.Group.GL.NormalizedCharacterSupplement
import Langlands.BushnellKutzko.BetaExtension
import Langlands.BushnellKutzko.MaximalSimpleTypeIntertwiningProof
import Langlands.BushnellKutzko.SimpleTypeExtensionGroup
import Langlands.BushnellKutzko.SubfieldValuationShifts
import Langlands.LocalField.LocalFieldArithmetic

/-! # The group `Eˣ J` of a maximal simple type -/

noncomputable section

open ValuativeRel
open scoped NNReal

namespace Langlands.BushnellKutzko

section PairNormalizer

variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W] {J : Subgroup G}

/-- The elements `h` normalizing `J` for which `j ↦ ρ (h j h⁻¹)` is equivalent to `ρ`. -/
def pairNormalizer (ρ : Representation ℂ J W) : Subgroup G where
  carrier := {h | ∃ hN : h ∈ Subgroup.normalizer (J : Set G), ∃ T : W ≃ₗ[ℂ] W, ∀ (j : J) (w : W),
      T (ρ j w) = ρ ⟨h * j * h⁻¹, (Subgroup.mem_normalizer_iff.1 hN j).1 j.2⟩ (T w)}
  one_mem' := by
    refine ⟨(Subgroup.normalizer (J : Set G)).one_mem, LinearEquiv.refl ℂ W, fun j w => ?_⟩
    have hj : (⟨1 * (j : G) * 1⁻¹, (Subgroup.mem_normalizer_iff.1
        (Subgroup.normalizer (J : Set G)).one_mem j).1 j.2⟩ : J) = j := Subtype.ext (by group)
    rw [hj]
    rfl
  mul_mem' := by
    rintro a b ⟨ha, Ta, hTa⟩ ⟨hb, Tb, hTb⟩
    refine ⟨(Subgroup.normalizer (J : Set G)).mul_mem ha hb, Tb.trans Ta, fun j w => ?_⟩
    change Ta (Tb _) = _
    rw [hTb, hTa]
    congr 2
    apply Subtype.ext
    change a * (b * (j : G) * b⁻¹) * a⁻¹ = a * b * j * (a * b)⁻¹
    group
  inv_mem' := by
    rintro a ⟨ha, Ta, hTa⟩
    refine ⟨(Subgroup.normalizer (J : Set G)).inv_mem ha, Ta.symm, fun j w => ?_⟩
    apply Ta.injective
    rw [LinearEquiv.apply_symm_apply, hTa, LinearEquiv.apply_symm_apply]
    congr 2
    apply Subtype.ext
    change (j : G) = a * (a⁻¹ * (j : G) * a⁻¹⁻¹) * a⁻¹
    group

theorem mem_pairNormalizer_of_mem (ρ : Representation ℂ J W) {k : G} (hk : k ∈ J) :
    k ∈ pairNormalizer ρ := by
  show ∃ hN : _, _
  refine ⟨Subgroup.le_normalizer hk, ?_⟩
  let kJ : J := ⟨k, hk⟩
  let T : W ≃ₗ[ℂ] W :=
    { toLinearMap := ρ kJ
      invFun := ρ kJ⁻¹
      left_inv := fun w => by
        show ρ kJ⁻¹ (ρ kJ w) = w
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      right_inv := fun w => by
        show ρ kJ (ρ kJ⁻¹ w) = w
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] }
  refine ⟨T, fun j w => ?_⟩
  change ρ kJ (ρ j w) = ρ _ (ρ kJ w)
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  congr 2
  apply Subtype.ext
  change k * (j : G) = k * j * k⁻¹ * k
  group

theorem le_pairNormalizer (ρ : Representation ℂ J W) : J ≤ pairNormalizer ρ :=
  fun _ hk => mem_pairNormalizer_of_mem ρ hk

theorem mem_pairNormalizer_of_mem_center (ρ : Representation ℂ J W) {z : G}
    (hz : z ∈ Subgroup.center G) : z ∈ pairNormalizer ρ := by
  have hc (g : G) : z * g * z⁻¹ = g := by
    rw [(Subgroup.mem_center_iff.1 hz g).symm, mul_inv_cancel_right]
  have hN : z ∈ Subgroup.normalizer (J : Set G) := Subgroup.mem_normalizer_iff.2 fun g => by rw [hc]
  refine ⟨hN, LinearEquiv.refl ℂ W, fun j w => ?_⟩
  have hj : (⟨z * (j : G) * z⁻¹, (Subgroup.mem_normalizer_iff.1 hN j).1 j.2⟩ : J) = j :=
    Subtype.ext (hc j)
  rw [hj]
  rfl

/-- A pair isomorphism between `x · (J, ρ)` and `(J, ρ)` puts `x` in the pair normalizer. -/
theorem mem_pairNormalizer_of_isPairIsomorphic (ρ : Representation ℂ J W) {x : G}
    (h : IsPairIsomorphic (conjRepresentation x ρ) ρ) : x ∈ pairNormalizer ρ := by
  obtain ⟨hJ, ⟨e⟩⟩ := h
  have hN : x ∈ Subgroup.normalizer (J : Set G) := Subgroup.mem_normalizer_iff_map_conj_eq.mpr hJ
  refine ⟨hN, e.toLinearEquiv, fun j w => ?_⟩
  have key := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap
    ⟨x * j * x⁻¹, (Subgroup.mem_normalizer_iff.1 hN j).1 j.2⟩ w
  simp only [Representation.Equiv.coe_toIntertwiningMap] at key
  rw [show e.toLinearEquiv w = e w from rfl, ← key]
  refine congrArg e ?_
  change ρ j w = ρ ((conjSubgroupEquiv x J).symm _) w
  refine congrArg (fun k => ρ k w) ?_
  apply (conjSubgroupEquiv x J).injective
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext rfl

/-- Transport of the pair normalizer along a group isomorphism. -/
theorem mem_pairNormalizer_comp_equivMap {H : Type*} [Group H] (φ : G ≃* H)
    (ρ : Representation ℂ (J.map φ.toMonoidHom) W) {h : G} (hh : φ h ∈ pairNormalizer ρ) :
    h ∈ pairNormalizer
      (ρ.comp (J.equivMapOfInjective φ.toMonoidHom φ.injective).toMonoidHom) := by
  obtain ⟨hN, T, hT⟩ := hh
  have hmem (g : G) : g ∈ J ↔ φ.toMonoidHom g ∈ J.map φ.toMonoidHom :=
    (Subgroup.mem_map_iff_mem φ.injective).symm
  have hN' : h ∈ Subgroup.normalizer (J : Set G) := Subgroup.mem_normalizer_iff.2 fun g => by
    rw [hmem, hmem, map_mul, map_mul, map_inv]
    exact Subgroup.mem_normalizer_iff.1 hN (φ g)
  refine ⟨hN', T, fun j w => ?_⟩
  refine (hT (J.equivMapOfInjective φ.toMonoidHom φ.injective j) w).trans ?_
  refine congrArg (fun k => ρ k (T w)) (Subtype.ext ?_)
  change φ h * φ (j : G) * (φ h)⁻¹ = φ (h * j * h⁻¹)
  rw [map_mul, map_mul, map_inv]

end PairNormalizer

section NormKernel

variable {G K : Type*} [Group G] [Group K]

/-- Let `f : K → G` have image normalizing `J`, and let every `a : K` be `u * ϖ ^ k` with
`f u ∈ J`. If a positive character `N` is trivial on `J` but not on the image of `f`, then every
element of `J ⊔ f.range` with `N x = 1` lies in `J`. -/
theorem mem_of_mem_sup_range_of_map_eq_one (J : Subgroup G) (f : K →* G)
    (hf : f.range ≤ Subgroup.normalizer (J : Set G)) (N : G →* ℝ≥0ˣ)
    (hNJ : ∀ j ∈ J, N j = 1) (ϖ : K)
    (hdec : ∀ a : K, ∃ u : K, ∃ k : ℤ, f u ∈ J ∧ a = u * ϖ ^ k)
    {z : K} (hz : N (f z) ≠ 1) {x : G} (hx : x ∈ J ⊔ f.range) (hNx : N x = 1) : x ∈ J := by
  have hpow (k : ℤ) (h : N (f ϖ) ^ k = 1) : k = 0 := by
    have hϖ : N (f ϖ) ≠ 1 := by
      intro h1
      obtain ⟨u, m, hu, rfl⟩ := hdec z
      apply hz
      rw [map_mul, map_mul, map_zpow, map_zpow, hNJ _ hu, h1, one_zpow, one_mul]
    have h' : ((N (f ϖ) : ℝ≥0)) ^ k = 1 := by
      rw [← Units.val_zpow_eq_zpow_val, h, Units.val_one]
    exact (zpow_eq_one_iff_right₀ zero_le (fun h1 => hϖ (Units.ext h1))).1 h'
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left J f.range hf] at hx
  obtain ⟨j, hj, _, ⟨a, rfl⟩, rfl⟩ := hx
  obtain ⟨u, k, hu, rfl⟩ := hdec a
  have hk : k = 0 := by
    apply hpow
    rw [map_mul, map_mul, map_mul, map_zpow, map_zpow, hNJ _ hj, hNJ _ hu, one_mul,
      one_mul] at hNx
    exact hNx
  subst hk
  rw [zpow_zero, mul_one]
  exact J.mul_mem hj hu

end NormKernel

section MatrixGroup

universe uF uρ

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ψF : AddChar F ℂ}
  {J : Subgroup (GeneralLinear n F)} {ρ : SmoothRep.{0, uF, uρ} ℂ J}

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem representation_eq_glRepresentationToAut_comp (ρ : SmoothRep.{0, uF, uρ} ℂ J) :
    ρ.representation =
      (glRepresentationToAut ρ).comp (glSubgroupToAutEquiv J).toMonoidHom := by
  ext j : 1
  simp [glRepresentationToAut]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem mem_pairNormalizer_of_toLin {h : GeneralLinear n F}
    (hh : Matrix.GeneralLinearGroup.toLin h ∈ pairNormalizer (glRepresentationToAut ρ)) :
    h ∈ pairNormalizer ρ.representation := by
  rw [representation_eq_glRepresentationToAut_comp ρ]
  exact mem_pairNormalizer_comp_equivMap Matrix.GeneralLinearGroup.toLin _ hh

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The scalar matrix of `a` acts on `F^n` as the scalar `a`. -/
theorem toLin_scalar (a : Fˣ) :
    Matrix.GeneralLinearGroup.toLin (GeneralLinear.scalar (n := n) a) =
      Units.map (algebraMap F (Module.End F (Fin n → F))).toMonoidHom a := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  funext i
  simp [Module.algebraMap_end_apply, Matrix.mulVec, dotProduct, Matrix.scalar_apply,
    Matrix.diagonal_apply]

namespace GLSimpleTypeData

theorem toLin_fieldUnitsHom (d : GLSimpleTypeData ψF ρ) (u : d.parameterFieldˣ) :
    Matrix.GeneralLinearGroup.toLin (d.fieldUnitsHom u) =
      Units.map d.fieldEmbedding.toMonoidHom u := by
  simp [fieldUnitsHom]

/-- Every element of `Eˣ J` normalizes `J` and carries the type to an equivalent
representation. -/
theorem extensionSubgroup_le_pairNormalizer (d : GLSimpleTypeData ψF ρ) (hd : d.period = 1) :
    d.extensionSubgroup ≤ pairNormalizer ρ.representation := by
  refine sup_le (le_pairNormalizer _) ?_
  rintro _ ⟨u, rfl⟩
  apply mem_pairNormalizer_of_toLin
  rw [toLin_fieldUnitsHom]
  cases d with
  | positiveDepth S q e h =>
    change e = 1 at hd
    subst hd
    have hI := (maximalSimpleTypeIntertwining F (Fin n → F) ψF h.1 (glSubgroupToAut J) _
      (glRepresentationToAut ρ)).1 S q h
    exact mem_pairNormalizer_of_isPairIsomorphic _
      (hI.1 _ (show elementAlgebra S.b from u.val).2)
  | levelZero L e h =>
    apply mem_pairNormalizer_of_mem_center
    rw [Subgroup.mem_center_iff]
    intro g
    exact Units.ext (Algebra.commutes (R := F) (u.val : F)
      (g : Module.End F (Fin n → F))).symm

/-- Every `h ∈ Eˣ J` normalizes `J`, and conjugation by `h` carries the type to an
equivalent representation. -/
theorem exists_linearEquiv_conj (d : GLSimpleTypeData ψF ρ) (hd : d.period = 1)
    {h : GeneralLinear n F} (hh : h ∈ d.extensionSubgroup) :
    ∃ hn : ∀ j ∈ J, h * j * h⁻¹ ∈ J, ∃ T : ρ ≃ₗ[ℂ] ρ, ∀ (j : J) (w : ρ),
      T (ρ.representation j w) = ρ.representation ⟨h * j * h⁻¹, hn j j.2⟩ (T w) := by
  obtain ⟨hN, T, hT⟩ := d.extensionSubgroup_le_pairNormalizer hd hh
  exact ⟨fun j hj => (Subgroup.mem_normalizer_iff.1 hN j).1 hj, T, hT⟩

/-- The type subgroup has finite-dimensional carrier. -/
theorem finiteDimensional (d : GLSimpleTypeData ψF ρ) (hd : d.period = 1) :
    FiniteDimensional ℂ ρ := by
  cases d with
  | positiveDepth S q e h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hpair⟩ := h
    obtain ⟨_, ⟨eq⟩⟩ := hpair
    exact LinearEquiv.finiteDimensional eq.toLinearEquiv.symm
  | levelZero L e h =>
    change e = 1 at hd
    subst hd
    obtain ⟨_, _, _, _, σ₀, _, _, _, φ, _, _, hpair⟩ := h
    obtain ⟨_, ⟨eq⟩⟩ := hpair
    exact LinearEquiv.finiteDimensional
      (eq.toLinearEquiv.trans (tensorPowerOneEquiv σ₀ φ).toLinearEquiv).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An irreducible representation has a nonzero carrier. -/
private theorem nontrivial_of_isIrreducible {H V : Type*} [Monoid H] [AddCommGroup V]
    [Module ℂ V] {σ : Representation ℂ H V} (hσ : σ.IsIrreducible) : Nontrivial V := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hσ
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) σ.asModule

/-- The type has a nonzero carrier. -/
theorem nontrivial (d : GLSimpleTypeData ψF ρ) (hd : d.period = 1) : Nontrivial ρ := by
  cases d with
  | positiveDepth S q e h =>
    change e = 1 at hd
    subst hd
    obtain ⟨_, _, _, _, _, _, _, _, η, hη, _, κ, hκ, _, _, σ₀, hσ₀, _, _, φ, _, _, σ, _, _,
      ⟨eσ⟩, ⟨_, ⟨eρ⟩⟩⟩ := h
    have := nontrivial_of_isIrreducible hη.2.2.1
    obtain ⟨eκ⟩ := hκ.2.2.1
    have := nontrivial_of_isIrreducible hσ₀
    have : Nontrivial _ := eκ.toLinearEquiv.toEquiv.nontrivial
    have : Nontrivial _ := (eσ.trans (tensorPowerOneEquiv σ₀ φ)).toLinearEquiv.toEquiv.nontrivial
    exact eρ.toLinearEquiv.toEquiv.nontrivial
  | levelZero L e h =>
    change e = 1 at hd
    subst hd
    obtain ⟨_, _, _, _, σ₀, hσ₀, _, _, φ, _, _, _, ⟨eρ⟩⟩ := h
    have := nontrivial_of_isIrreducible hσ₀
    exact (eρ.trans (tensorPowerOneEquiv σ₀ φ)).toLinearEquiv.toEquiv.nontrivial

/-- Every element intertwining the type with itself lies in `Eˣ J`. -/
theorem mem_extensionSubgroup_of_intertwines (d : GLSimpleTypeData ψF ρ) (hd : d.period = 1)
    {x : GeneralLinear n F} (hx : Intertwines ρ.representation ρ.representation x) :
    x ∈ d.extensionSubgroup := by
  have hA : Matrix.GeneralLinearGroup.toLin x ∈
      representationSelfIntertwining (glRepresentationToAut ρ) := by
    have h := (selfIntertwines_comp_mulEquiv_iff
      (Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := F)).toMonoidHom
      Matrix.GeneralLinearGroup.toLin.injective (glSubgroupToAutEquiv J) (fun _ => rfl)
      (glRepresentationToAut ρ) x).1
    rw [← representation_eq_glRepresentationToAut_comp] at h
    exact h hx
  suffices key : ∃ u : d.parameterFieldˣ, ∃ k ∈ J, x = d.fieldUnitsHom u * k by
    obtain ⟨u, k, hk, rfl⟩ := key
    exact d.extensionSubgroup.mul_mem (le_sup_right (a := J) ⟨u, rfl⟩)
      (le_extensionSubgroup d hk)
  cases d with
  | positiveDepth S q e h =>
    change e = 1 at hd
    subst hd
    have hI := (maximalSimpleTypeIntertwining F (Fin n → F) ψF h.1 (glSubgroupToAut J) _
      (glRepresentationToAut ρ)).1 S q h
    rw [hI.2] at hA
    obtain ⟨a, ha, b, ⟨k, hk, rfl⟩, hab⟩ := hA
    obtain ⟨_, _, _, hS, _⟩ := id h
    let : Field (elementAlgebra S.b) := hS.1.1.fst.toField
    have := S.chain.nontrivialSpace
    let y : elementAlgebra S.b := ⟨a.val, ha⟩
    have hy : y ≠ 0 := fun he => a.ne_zero (congrArg Subtype.val he)
    let u : (positiveDepth S q 1 h).parameterFieldˣ := Units.mk0 y hy
    refine ⟨u, k, hk, ?_⟩
    apply Matrix.GeneralLinearGroup.toLin.injective
    rw [map_mul, toLin_fieldUnitsHom, ← hab]
    exact congrArg (· * _) (Units.ext rfl)
  | levelZero L e h =>
    change e = 1 at hd
    subst hd
    rw [levelZeroSimpleTypeIntertwining L h] at hA
    obtain ⟨_, ⟨c, rfl⟩, b, ⟨k, hk, rfl⟩, hab⟩ := hA
    refine ⟨Units.map (algebraMap F (levelZero L 1 h).parameterField).toMonoidHom c, k, hk, ?_⟩
    apply Matrix.GeneralLinearGroup.toLin.injective
    rw [map_mul, toLin_fieldUnitsHom, ← hab]
    refine congrArg (· * _) (Units.ext ?_)
    simp only [Units.coe_map]
    rfl

/-- On the image of `Fˣ` in `Eˣ`, the field embedding gives scalar matrices. -/
theorem fieldUnitsHom_algebraMap (d : GLSimpleTypeData ψF ρ) (a : Fˣ) :
    d.fieldUnitsHom (Units.map (algebraMap F d.parameterField).toMonoidHom a) =
      GeneralLinear.scalar a := by
  apply Matrix.GeneralLinearGroup.toLin.injective
  rw [toLin_fieldUnitsHom, toLin_scalar]
  apply Units.ext
  simp

/-- Every unit of `E` is a unit with image in `J` times an integer power of one fixed unit
(a uniformizer of `E`). -/
theorem exists_zpow_decomposition (d : GLSimpleTypeData ψF ρ) :
    ∃ ϖ : d.parameterFieldˣ, ∀ a : d.parameterFieldˣ, ∃ u : d.parameterFieldˣ, ∃ k : ℤ,
      d.fieldUnitsHom u ∈ J ∧ a = u * ϖ ^ k := by
  cases d with
  | positiveDepth S q e h =>
    obtain ⟨_, _, _, hS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hpair⟩ := id h
    let : Field (elementAlgebra S.b) := hS.1.1.fst.toField
    have : FiniteDimensional F (elementAlgebra S.b) :=
      S.chain.finiteDimensional_subfield (elementAlgebra S.b)
    have := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
    have := subfieldIntegers_isFractionRing F (elementAlgebra S.b)
    obtain ⟨ϖ, hϖ⟩ :=
      IsDiscreteValuationRing.exists_irreducible (subfieldIntegers F (elementAlgebra S.b))
    refine ⟨subfieldIntegerUnit (elementAlgebra S.b) hϖ.ne_zero, fun a => ?_⟩
    obtain ⟨k, u, hu⟩ := subfieldUnit_factorization (elementAlgebra S.b) hϖ a
    refine ⟨subfieldIntegerUnits (elementAlgebra S.b) u, k, ?_, hu⟩
    have hJ : glSubgroupToAut J = simpleJ S.chain S.n S.b q.tail := hpair.choose
    have hint (w : subfieldIntegers F (elementAlgebra S.b)) :
        ((w : elementAlgebra S.b) : Module.End F (Fin n → F)) ∈ S.chain.order := by
      rw [LatticeChain.mem_order]
      intro i v hv
      exact S.chain.subfieldInteger_smul_mem (elementAlgebra S.b) hS.1.1.snd i w hv
    have key (w : (subfieldIntegers F (elementAlgebra S.b))ˣ) :
        Units.map (elementAlgebra S.b).val.toMonoidHom
            (subfieldIntegerUnits (elementAlgebra S.b) w) ∈
          relativeUnitFiltration S.chain S.b 0 := by
      refine ⟨?_, (LatticeChain.mem_unitFiltration_zero _).2 ⟨hint _, ?_⟩⟩
      · have hb : S.b ∈ elementAlgebra S.b := Algebra.self_mem_adjoin_singleton F S.b
        exact congrArg Subtype.val (mul_comm (⟨S.b, hb⟩ : elementAlgebra S.b)
          ((w : subfieldIntegers F (elementAlgebra S.b)) : elementAlgebra S.b))
      · rw [← map_inv, ← map_inv]
        exact hint _
    suffices hA : Matrix.GeneralLinearGroup.toLin
        ((positiveDepth S q e h).fieldUnitsHom (subfieldIntegerUnits (elementAlgebra S.b) u)) ∈
          glSubgroupToAut J from
      (Subgroup.mem_map_iff_mem Matrix.GeneralLinearGroup.toLin.injective).1 hA
    rw [hJ]
    erw [toLin_fieldUnitsHom]
    exact relativeUnitFiltration_le_simpleJ _ _ _ _ (key u)
  | levelZero L e h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpair⟩ := id h
    have hJ : glSubgroupToAut J = L.unitFiltration 0 := hpair.choose
    have : IsFractionRing 𝒪[F] F := (Valuation.integer.integers (valuation F)).isFractionRing
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
    have hϖ0 : (ϖ : F) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have hdecF (a : Fˣ) : ∃ u : 𝒪[F]ˣ, ∃ k : ℤ,
        a = Units.map (algebraMap 𝒪[F] F).toMonoidHom u * Units.mk0 (ϖ : F) hϖ0 ^ k := by
      obtain ⟨k, u, hu⟩ :=
        IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ (Units.ne_zero a)
      refine ⟨u, k, Units.ext ?_⟩
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
      rw [Units.smul_def, Algebra.smul_def] at hu
      exact hu
    have hint (w : 𝒪[F]) :
        algebraMap F (Module.End F (Fin n → F)) (w : F) ∈ L.order := by
      rw [LatticeChain.mem_order]
      intro i v hv
      rw [Module.algebraMap_end_apply]
      exact (L.lattice i).smul_mem w hv
    have key (w : 𝒪[F]ˣ) :
        Units.map (Algebra.ofId F (Module.End F (Fin n → F))).toMonoidHom
            (Units.map (algebraMap 𝒪[F] F).toMonoidHom w) ∈ L.unitFiltration 0 := by
      rw [LatticeChain.mem_unitFiltration_zero]
      refine ⟨hint _, ?_⟩
      rw [← map_inv, ← map_inv]
      exact hint _
    have hmem (x : Fˣ) (hx : ∃ w : 𝒪[F]ˣ, x = Units.map (algebraMap 𝒪[F] F).toMonoidHom w) :
        (levelZero (ψF := ψF) L e h).fieldUnitsHom x ∈ J := by
      suffices hA : Matrix.GeneralLinearGroup.toLin ((levelZero (ψF := ψF) L e h).fieldUnitsHom x) ∈
          glSubgroupToAut J from
        (Subgroup.mem_map_iff_mem Matrix.GeneralLinearGroup.toLin.injective).1 hA
      rw [hJ]
      erw [toLin_fieldUnitsHom]
      obtain ⟨w, rfl⟩ := hx
      exact key w
    refine ⟨(Units.mk0 (ϖ : F) hϖ0 : Fˣ), fun a => ?_⟩
    obtain ⟨u, k, hu⟩ := hdecF a
    exact ⟨(Units.map (algebraMap 𝒪[F] F).toMonoidHom u : Fˣ), k, hmem _ ⟨u, rfl⟩, hu⟩

/-- For a maximal simple type, the elements of `Eˣ J` with `|det g| = 1` form a compact
set: it is `J` itself. -/
theorem extensionSubgroup_inter_determinantNorm_eq (d : GLSimpleTypeData ψF ρ)
    (hd : d.period = 1) (hn : 0 < n) :
    (d.extensionSubgroup : Set (GeneralLinear n F)) ∩
      {g | (LocalFieldData.ofInstances F).determinantNorm n g = 1} = J := by
  set T := LocalFieldData.ofInstances F
  have hNJ : ∀ j ∈ J, T.determinantNorm n j = 1 :=
    T.determinantNorm_eq_one_of_mem_compact n J d.isCompact_isOpen.1
  obtain ⟨ϖ, hdec⟩ := d.exists_zpow_decomposition
  have hf : d.fieldUnitsHom.range ≤ Subgroup.normalizer (J : Set (GeneralLinear n F)) :=
    (le_sup_right (a := J)).trans
      ((d.extensionSubgroup_le_pairNormalizer hd).trans fun _ h => h.1)
  have hπ : T.uniformizer ≠ 0 := by
    intro h0
    have ho := T.ord_uniformizer
    rw [h0, T.ord_zero] at ho
    exact zero_ne_one ho
  have hz : T.determinantNorm n
      (d.fieldUnitsHom (Units.map (algebraMap F d.parameterField).toMonoidHom
        (Units.mk0 T.uniformizer hπ))) ≠ 1 := by
    rw [fieldUnitsHom_algebraMap, LocalFieldData.determinantNorm_scalar]
    intro h1
    have h2 := congrArg (fun x : ℝ≥0ˣ => ((x : ℝ≥0) : ℝ)) h1
    simp only [Units.val_pow_eq_pow_val, NNReal.coe_pow, LocalFieldData.normalizedAbsUnits_coe,
      Units.val_one, NNReal.coe_one, Units.val_mk0, T.normalizedAbs_uniformizer] at h2
    have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
    have hlt : ((T.residueCardinality : ℝ) ^ (-1 : ℤ)) ^ n < 1 :=
      pow_lt_one₀ (by positivity) (by rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ hq)
        hn.ne'
    exact hlt.ne h2
  ext x
  exact ⟨fun ⟨hx, hNx⟩ => mem_of_mem_sup_range_of_map_eq_one J d.fieldUnitsHom hf
    (T.determinantNorm n) hNJ ϖ hdec hz hx hNx,
    fun hx => ⟨d.le_extensionSubgroup hx, hNJ x hx⟩⟩

/-- For a maximal simple type, `Eˣ J ∩ ker |det|` is compact. -/
theorem isCompact_extensionSubgroup_inter_determinantNorm (d : GLSimpleTypeData ψF ρ)
    (hd : d.period = 1) (hn : 0 < n) :
    IsCompact ((d.extensionSubgroup : Set (GeneralLinear n F)) ∩
      {g | (LocalFieldData.ofInstances F).determinantNorm n g = 1}) := by
  rw [d.extensionSubgroup_inter_determinantNorm_eq hd hn]
  exact d.isCompact_isOpen.1

end GLSimpleTypeData

end MatrixGroup

end Langlands.BushnellKutzko
