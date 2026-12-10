import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra
import Langlands.Representation.RealReductive.ZeroReductive
import Langlands.Representation.RealReductive.Regular
import Langlands.Representation.RealReductive.CartanSubgroupNormalizer
import Langlands.Representation.RealReductive.ProductExpChart

/-! # The Weyl discriminant of `⁰G` -/

noncomputable section

open Polynomial

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-! ## The decomposition `𝔤 = ⁰𝔤 ⊕ 𝔰` -/

/-- For a group of inner type, the split Lie algebra meets the Lie algebra of `⁰G` in zero. -/
theorem disjoint_lieSplitComponent_lieZeroGroup (hR : R.IsInnerType) :
    Disjoint R.lieSplitComponent R.lieZeroGroup := by
  rw [Submodule.disjoint_def]
  intro X hS hZ
  have h := splitComponentProduct 𝔸 G R
  let b := R.integralWeightBasis
  exact (h.2.1.2 b.1 b.2.1 b.2.2).2.2.2.2.2.2 X hS
    ((((h.2.2 hR).2 b.1 b.2.1 b.2.2).1 (R.exp X)).mp ((R.mem_lieZeroGroup_iff_exp X).mp hZ))

/-- For a group of inner type, `𝔤 = ⁰𝔤 ⊕ 𝔰`. -/
theorem isCompl_lieZeroGroup_lieSplitComponent (hR : R.IsInnerType) :
    IsCompl R.lieZeroGroup R.lieSplitComponent := by
  refine ⟨(R.disjoint_lieSplitComponent_lieZeroGroup hR).symm, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro X _
  obtain ⟨Y, hY, hXY⟩ := R.exists_sub_mem_lieZeroGroup hR X
  exact Submodule.mem_sup.mpr ⟨X - Y, hXY, Y, hY, sub_add_cancel X Y⟩

/-- The Lie algebra of `R.zeroReductive hR` is `⁰𝔤 = R.lieZeroGroup`. -/
def zeroReductiveLieEquiv (hR : R.IsInnerType) :
    (R.zeroReductive hR).lieAlgebra ≃ₗ[ℝ] R.lieZeroGroup where
  toFun X := ⟨⟨X, ((R.mem_lieAlgebra_zeroReductive hR).mp X.2).1⟩,
    ((R.mem_lieAlgebra_zeroReductive hR).mp X.2).2⟩
  invFun X := ⟨X.1.1, (R.mem_lieAlgebra_zeroReductive hR).mpr ⟨X.1.2, X.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem coe_coe_zeroReductiveLieEquiv (hR : R.IsInnerType)
    (X : (R.zeroReductive hR).lieAlgebra) :
    (((R.zeroReductiveLieEquiv hR X : R.lieZeroGroup) : R.lieAlgebra) : 𝔸) = X :=
  rfl

/-- The adjoint action preserves `⁰𝔤`. -/
theorem adjoint_mem_lieZeroGroup (g : G) {X : R.lieAlgebra} (hX : X ∈ R.lieZeroGroup) :
    R.adjoint g X ∈ R.lieZeroGroup := by
  rw [mem_lieZeroGroup_iff_exp, exp_adjoint_eq]
  exact R.zeroGroup_normal.conj_mem _ ((R.mem_lieZeroGroup_iff_exp X).mp hX) g

private theorem commute_of_forall_commute_exp' {x y : 𝔸}
    (h : letI := moduleNormedRing 𝔸
      ∀ t : ℝ, Commute (NormedSpace.exp (t • x)) y) : Commute x y := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • x)) x 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const x (0 : ℝ)
  have hl := hd.mul_const y
  have hr := hd.const_mul y
  have he : (fun t : ℝ => NormedSpace.exp (t • x) * y) =
      (fun t : ℝ => y * NormedSpace.exp (t • x)) :=
    funext fun t => (h t).eq
  rw [he] at hl
  exact hl.unique hr

/-- For a group of inner type, the adjoint action is trivial on the split Lie algebra, since
`A_G = exp 𝔰` is central. -/
theorem adjoint_eq_self_of_mem_lieSplitComponent (hR : R.IsInnerType) (g : G)
    {X : R.lieAlgebra} (hX : X ∈ R.lieSplitComponent) : R.adjoint g X = X := by
  let := moduleNormedRing 𝔸
  rw [adjoint_eq_self_iff_commute]
  apply Commute.symm
  apply commute_of_forall_commute_exp'
  intro t
  have hc : R.exp (t • X) ∈ Subgroup.center G :=
    ((splitComponentProduct 𝔸 G R).2.2 hR).1.1
      (R.exp_mem_splitComponent (R.lieSplitComponent.smul_mem t hX))
  have hgc : R.exp (t • X) * g = g * R.exp (t • X) := (Subgroup.mem_center_iff.mp hc g).symm
  have h := congrArg (fun x : G => ((R.toUnits x : 𝔸ˣ) : 𝔸)) hgc
  simp only [map_mul, Units.val_mul, coe_toUnits_exp] at h
  exact h

/-- The adjoint action of an element `exp Y`, `Y ∈ 𝔰`, of the split component is trivial. -/
theorem adjoint_exp_of_mem_lieSplitComponent {Y : R.lieAlgebra}
    (hY : Y ∈ R.lieSplitComponent) (X : R.lieAlgebra) : R.adjoint (R.exp Y) X = X := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  rw [adjoint_eq_self_iff_commute, coe_toUnits_exp]
  exact Commute.exp_left (R.commute_of_mem_lieSplitComponent hY X)

/-! ## The characteristic polynomial of the adjoint action -/

/-- The adjoint action of `g` on `⁰𝔤 = R.lieZeroGroup`. -/
def adjointZero (g : G) : R.lieZeroGroup →ₗ[ℝ] R.lieZeroGroup :=
  (R.adjoint g).toLinearMap.restrict fun _ hX => R.adjoint_mem_lieZeroGroup g hX

@[simp] theorem coe_adjointZero_apply (g : G) (X : R.lieZeroGroup) :
    ((R.adjointZero g X : R.lieZeroGroup) : R.lieAlgebra) = R.adjoint g X :=
  rfl

/-- For a group of inner type, `det(T - Ad g)` on `𝔤` is `det(T - Ad g)` on `⁰𝔤` times
`(T - 1)^{dim 𝔰}`. -/
theorem charpoly_adjoint_eq (hR : R.IsInnerType) (g : G) :
    (R.adjoint g).toLinearMap.charpoly =
      (R.adjointZero g).charpoly * (X - 1) ^ Module.finrank ℝ R.lieSplitComponent := by
  let e := Submodule.prodEquivOfIsCompl _ _ (R.isCompl_lieZeroGroup_lieSplitComponent hR)
  have h : e.symm.conj (R.adjoint g).toLinearMap =
      (R.adjointZero g).prodMap (1 : R.lieSplitComponent →ₗ[ℝ] R.lieSplitComponent) := by
    apply LinearMap.ext
    rintro ⟨Y, Z⟩
    rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
    simp only [e, LinearEquiv.coe_coe, Submodule.coe_prodEquivOfIsCompl',
      LinearMap.prodMap_apply, Module.End.one_apply, map_add, coe_adjointZero_apply]
    rw [R.adjoint_eq_self_of_mem_lieSplitComponent hR g Z.property]
  rw [← LinearMap.charpoly_one, ← LinearMap.charpoly_prodMap, ← h, LinearEquiv.charpoly_conj]

/-- On `g ∈ ⁰G`, the adjoint action of the real reductive structure on `⁰G` is the adjoint
action on `⁰𝔤`. -/
theorem charpoly_adjoint_zeroReductive (hR : R.IsInnerType) (g : R.zeroGroup) :
    ((R.zeroReductive hR).adjoint g).toLinearMap.charpoly = (R.adjointZero (g : G)).charpoly := by
  have h : (R.zeroReductiveLieEquiv hR).conj ((R.zeroReductive hR).adjoint g).toLinearMap =
      R.adjointZero (g : G) := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    apply Subtype.ext
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [LinearEquiv.coe_coe, coe_coe_zeroReductiveLieEquiv, coe_adjoint_apply,
      zeroReductive_toUnits_apply, coe_adjointZero_apply]
    rfl
  rw [← h, LinearEquiv.charpoly_conj]

/-- The Weyl discriminant coefficients of `g ∈ ⁰G` for `G` are those for `⁰G`, shifted by
`dim 𝔰`. -/
theorem weylDiscriminantCoefficients_eq (hR : R.IsInnerType) (g : R.zeroGroup) (j : ℕ) :
    R.weylDiscriminantCoefficients (g : G) j =
      if Module.finrank ℝ R.lieSplitComponent ≤ j then
        (R.zeroReductive hR).weylDiscriminantCoefficients g
          (j - Module.finrank ℝ R.lieSplitComponent)
      else 0 := by
  unfold weylDiscriminantCoefficients
  rw [R.charpoly_adjoint_eq hR, R.charpoly_adjoint_zeroReductive hR, mul_comp, pow_comp,
    sub_comp, X_comp, one_comp, map_one, add_sub_cancel_right, coeff_mul_X_pow']

/-! ## The Weyl discriminant and regular elements -/

private theorem exists_zeroProjection (hR : R.IsInnerType) :
    ∃ p : G →* R.zeroGroup, Continuous p ∧ (∀ m : R.zeroGroup, p m = m) ∧
      ∀ g : G, ∃ Y ∈ R.lieSplitComponent, g = (p g : G) * R.exp Y := by
  obtain ⟨e, he⟩ := ((splitComponentProduct 𝔸 G R).2.2 hR).1.2
  refine ⟨(MonoidHom.fst R.zeroGroup R.splitComponent).comp e.symm.toMulEquiv.toMonoidHom,
    continuous_fst.comp e.symm.continuous, fun m => ?_, fun g => ?_⟩
  · have h1 : e (m, 1) = (m : G) := by rw [he]; simp
    have h2 : e.symm (m : G) = (m, 1) := by rw [← h1, e.symm_apply_apply]
    change (e.symm (m : G)).1 = m
    rw [h2]
  · obtain ⟨Y, hY, hYe⟩ := R.mem_splitComponent.mp (e.symm g).2.property
    refine ⟨Y, hY, ?_⟩
    have h := he (e.symm g)
    rw [e.apply_symm_apply] at h
    rw [hYe]
    exact h

private theorem weylDiscriminantCoefficients_mul_exp {Y : R.lieAlgebra}
    (hY : Y ∈ R.lieSplitComponent) (g : G) (j : ℕ) :
    R.weylDiscriminantCoefficients (g * R.exp Y) j = R.weylDiscriminantCoefficients g j := by
  have h : R.adjoint (R.exp Y) = 1 :=
    LinearEquiv.ext fun X => R.adjoint_exp_of_mem_lieSplitComponent hY X
  unfold weylDiscriminantCoefficients
  rw [map_mul, h, mul_one]

private theorem nat_find_eq_add {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ∃ n, p n) (hq : ∃ n, q n) (d : ℕ) (h1 : ∀ j, p (j + d) ↔ q j)
    (h2 : ∀ j < d, ¬ p j) : Nat.find hp = Nat.find hq + d := by
  rw [Nat.find_eq_iff]
  refine ⟨(h1 _).mpr (Nat.find_spec hq), fun n hn hpn => ?_⟩
  by_cases hnd : n < d
  · exact h2 n hnd hpn
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + d := ⟨n - d, by omega⟩
    exact Nat.find_min hq (by omega : k < Nat.find hq) ((h1 k).mp hpn)

private theorem exists_coeff_iff (hR : R.IsInnerType) (j : ℕ) :
    (∃ g ∈ connectedComponent (1 : G),
        R.weylDiscriminantCoefficients g (j + Module.finrank ℝ R.lieSplitComponent) ≠ 0) ↔
      ∃ m ∈ connectedComponent (1 : R.zeroGroup),
        (R.zeroReductive hR).weylDiscriminantCoefficients m j ≠ 0 := by
  obtain ⟨p, hp, hpm, hpg⟩ := R.exists_zeroProjection hR
  constructor
  · rintro ⟨g, hg, hne⟩
    refine ⟨p g, ?_, ?_⟩
    · have h := hp.image_connectedComponent_subset (1 : G)
      rw [map_one] at h
      exact h ⟨g, hg, rfl⟩
    · obtain ⟨Y, hY, hgY⟩ := hpg g
      rw [hgY, R.weylDiscriminantCoefficients_mul_exp hY, R.weylDiscriminantCoefficients_eq hR,
        ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel] at hne
      exact hne
  · rintro ⟨m, hm, hne⟩
    refine ⟨(m : G), ?_, ?_⟩
    · have h := continuous_subtype_val.image_connectedComponent_subset (1 : R.zeroGroup)
      exact h ⟨m, hm, rfl⟩
    · rw [R.weylDiscriminantCoefficients_eq hR, ite_eq_left (Nat.le_add_left _ _),
        Nat.add_sub_cancel]
      exact hne

private theorem not_exists_coeff_lt (hR : R.IsInnerType) (j : ℕ)
    (hj : j < Module.finrank ℝ R.lieSplitComponent) :
    ¬ ∃ g ∈ connectedComponent (1 : G), R.weylDiscriminantCoefficients g j ≠ 0 := by
  obtain ⟨p, -, -, hpg⟩ := R.exists_zeroProjection hR
  rintro ⟨g, -, hne⟩
  obtain ⟨Y, hY, hgY⟩ := hpg g
  rw [hgY, R.weylDiscriminantCoefficients_mul_exp hY, R.weylDiscriminantCoefficients_eq hR,
    ite_eq_right (Nat.not_le.mpr hj)] at hne
  exact hne rfl

/-- For a group of inner type, the Weyl discriminant of `g ∈ ⁰G` for the real reductive
structure on `⁰G` is its Weyl discriminant for `G`. -/
theorem weylDiscriminant_zeroReductive (hR : R.IsInnerType) (g : R.zeroGroup) :
    (R.zeroReductive hR).weylDiscriminant g = R.weylDiscriminant (g : G) := by
  classical
  unfold weylDiscriminant
  rw [nat_find_eq_add _ _ (Module.finrank ℝ R.lieSplitComponent) (R.exists_coeff_iff hR)
    (R.not_exists_coeff_lt hR), R.weylDiscriminantCoefficients_eq hR,
    ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]

/-- For a group of inner type, `g ∈ ⁰G` is regular for the real reductive structure on `⁰G`
if and only if it is regular for `G`. -/
theorem isRegular_zeroReductive_iff (hR : R.IsInnerType) (g : R.zeroGroup) :
    (R.zeroReductive hR).IsRegular g ↔ R.IsRegular (g : G) := by
  unfold IsRegular
  rw [R.weylDiscriminant_zeroReductive hR]

end Langlands.RealReductive.RealReductiveGroup
