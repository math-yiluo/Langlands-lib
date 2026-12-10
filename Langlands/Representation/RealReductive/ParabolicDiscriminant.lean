import Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar
import Langlands.Representation.RealReductive.NilradicalDeterminant
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof
import Langlands.Representation.RealReductive.CartanMaximalAbelian
import Langlands.Representation.RealReductive.CartanRegularLieAlgebra
import Langlands.Representation.RealReductive.RankOneParabolicCompact
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # The Weyl discriminant of a Levi element -/

noncomputable section

set_option autoImplicit false

open Filter Function LinearMap LieAlgebra Module Polynomial
open scoped Topology

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup Langlands.Shimura

open private disjoint_iwasawaNilpotentSpace_zero_sup_dagger
  daggerLie_daggerLie from Langlands.Representation.RealReductive.IwasawaLieAlgebra

open private leviRegularExp toUnits_leviRegularExp
  tendsto_nilradicalLeviAd_regular from Langlands.Representation.RealReductive.ParabolicNilradicalLangMap

open private rank_le_natTrailingDegree_charpoly_adjointDifference from
  Langlands.Representation.RealReductive.RegularFixedCartan

open private exists_weylDiscriminantCoefficient_ne_zero from
  Langlands.Representation.RealReductive.Regular

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private def leviLieInclusion : P.leviGroup.lieAlgebra →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion fun _ h => (P.mem_leviLie.mp (P.mem_leviGroup_lieAlgebra.mp h)).1

private def nilradicalInclusion : P.nilradical →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion (by rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]; exact inf_le_left)

private theorem mem_zeroEigenspace_regularLie (X : R.lieAlgebra) :
    X ∈ (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace 0 ↔
      (X : 𝔸) ∈ P.leviGroup.lieAlgebra := by
  rw [P.mem_leviGroup_lieAlgebra, P.mem_leviLie, Module.End.mem_eigenspace_iff,
    zero_smul, ← Subtype.val_inj]
  change P.regular * (X : 𝔸) - X * P.regular = 0 ↔
    (X : 𝔸) ∈ R.lieAlgebra ∧ ∀ H ∈ P.splitPart, Commute (X : 𝔸) H
  rw [sub_eq_zero]
  exact ⟨fun h => ⟨X.property, fun H hH => (P.regular_spec X X.property h H hH).symm⟩,
    fun h => (h.2 _ P.regular_mem).symm⟩

private theorem range_leviLieInclusion :
    range P.leviLieInclusion = (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace 0 := by
  ext X
  rw [P.mem_zeroEigenspace_regularLie]
  constructor
  · rintro ⟨Y, rfl⟩
    exact Y.property
  · intro hX
    exact ⟨⟨X, hX⟩, Subtype.ext rfl⟩

private theorem range_nilradicalInclusion :
    range P.nilradicalInclusion = R.iwasawaNilpotentSpace P.regularLie := by
  rw [← R.contractionSpace_comap_lieAlgebra (R.mem_pSpace.mpr P.dagger_regular)]
  ext X
  change X ∈ range P.nilradicalInclusion ↔ (X : 𝔸) ∈ contractionSpace P.regularUnit
  constructor
  · rintro ⟨Y, rfl⟩
    exact P.nilradical_le_contractionSpace Y.property
  · intro hX
    have h : (X : 𝔸) ∈ P.nilradical := by
      rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
      exact ⟨X.property, hX⟩
    exact ⟨⟨X, h⟩, Subtype.ext rfl⟩

private theorem daggerLie_mem_range_leviLieInclusion {X : R.lieAlgebra}
    (hX : X ∈ range P.leviLieInclusion) : R.daggerLie X ∈ range P.leviLieInclusion := by
  rw [P.range_leviLieInclusion, P.mem_zeroEigenspace_regularLie, P.mem_leviGroup_lieAlgebra] at hX ⊢
  exact P.dagger_mem_leviLie hX

/-- The Lie algebra as the sum of the nilradical, the Levi Lie algebra, and the dagger image
of the nilradical. The last copy of the nilradical enters via `R.daggerLie`. -/
def leviNilradicalDecomposition :
    (P.nilradical × (P.leviGroup.lieAlgebra × P.nilradical)) ≃ₗ[ℝ] R.lieAlgebra := by
  let l := P.leviLieInclusion
  let n := P.nilradicalInclusion
  let nOpp := R.daggerLie.comp n
  let F := n.coprod (l.coprod nOpp)
  have hP : P.regularLie ∈ R.pSpace := R.mem_pSpace.mpr P.dagger_regular
  have h := disjoint_iwasawaNilpotentSpace_zero_sup_dagger R hP
  have hrOpp : range nOpp = (range n).map R.daggerLie := LinearMap.range_comp n R.daggerLie
  have hd : Disjoint (range n) (range l ⊔ range nOpp) := by
    rw [hrOpp, P.range_nilradicalInclusion, P.range_leviLieInclusion]
    exact h
  have hd' : Disjoint (range l) (range nOpp) := by
    rw [Submodule.disjoint_def]
    rintro _ hX ⟨Y, rfl⟩
    have hy : n Y ∈ range l := by
      simpa only [nOpp, LinearMap.comp_apply, daggerLie_daggerLie] using
        P.daggerLie_mem_range_leviLieInclusion hX
    have he := Submodule.disjoint_def.mp (hd.mono_right le_sup_left) (n Y) (mem_range_self n Y) hy
    simp only [nOpp, LinearMap.comp_apply, he, map_zero]
  have hkerL : ker l = ⊥ := ker_eq_bot.mpr fun _ _ he =>
    Subtype.ext (congrArg (fun X : R.lieAlgebra => (X : 𝔸)) he)
  have hkerN : ker n = ⊥ := ker_eq_bot.mpr fun _ _ he =>
    Subtype.ext (congrArg (fun X : R.lieAlgebra => (X : 𝔸)) he)
  have hkerOpp : ker nOpp = ⊥ := by
    apply ker_eq_bot.mpr
    intro X Y he
    have he' := congrArg R.daggerLie he
    simp only [nOpp, LinearMap.comp_apply, daggerLie_daggerLie] at he'
    exact (ker_eq_bot.mp hkerN) he'
  refine LinearEquiv.ofBijective F ⟨ker_eq_bot.mp ?_, range_eq_top.mp ?_⟩
  · rw [show F = n.coprod (l.coprod nOpp) from rfl, ker_coprod_of_disjoint_range]
    · rw [ker_coprod_of_disjoint_range l nOpp hd', hkerN, hkerL, hkerOpp,
        Submodule.prod_bot, Submodule.prod_bot]
    · rw [range_coprod]
      exact hd
  · change range (n.coprod (l.coprod nOpp)) = ⊤
    rw [range_coprod, range_coprod, hrOpp, P.range_nilradicalInclusion, P.range_leviLieInclusion,
      ← sup_assoc]
    exact R.iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top (R.mem_pSpace.mpr P.dagger_regular)

private theorem leviNilradicalDecomposition_apply
    (x : P.nilradical × (P.leviGroup.lieAlgebra × P.nilradical)) :
    P.leviNilradicalDecomposition x =
      P.nilradicalInclusion x.1 + (P.leviLieInclusion x.2.1 + R.daggerLie (P.nilradicalInclusion x.2.2)) :=
  rfl

private theorem adjoint_dagger_nilradicalInclusion (z : P.leviSubgroup) (Y : P.nilradical) :
    R.adjoint (z : G) (R.daggerLie (P.nilradicalInclusion Y)) =
      R.daggerLie (P.nilradicalInclusion (P.nilradicalLeviAd (P.leviGroup.cartan z) Y)) := by
  apply Subtype.ext
  change unitConjugation (R.toUnits (z : G)) (R.dagger (Y : 𝔸)) =
    R.dagger (unitConjugation (P.leviGroup.toUnits (P.leviGroup.cartan z)) (Y : 𝔸))
  rw [P.leviGroup.toUnits_cartan, P.leviGroup.cartanUnits_apply, P.leviGroup_dagger,
    P.leviGroup_toUnits_apply]
  simp only [unitConjugation_apply, inv_inv, R.dagger.apply_mul,
    ← AlgebraInvolution.units_val, R.dagger.units_inv, R.dagger.units_units, mul_assoc]

private theorem adjointDifference_decomposition (z : P.leviSubgroup) :
    P.leviNilradicalDecomposition.conj
      ((P.nilradicalLangLinear z⁻¹).prodMap
        ((P.leviGroup.adjointDifference z).prodMap
          (P.nilradicalLangLinear (P.leviGroup.cartan z)⁻¹))) =
      R.adjointDifference (z : G) := by
  ext x : 1
  obtain ⟨⟨X, Y, Z⟩, rfl⟩ := P.leviNilradicalDecomposition.surjective x
  rw [LinearEquiv.conj_apply_apply, P.leviNilradicalDecomposition.symm_apply_apply]
  simp only [P.leviNilradicalDecomposition_apply, LinearMap.prodMap_apply, nilradicalLangLinear,
    inv_inv, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
    R.adjointDifference_apply, P.leviGroup.adjointDifference_apply, map_sub, map_add,
    P.adjoint_dagger_nilradicalInclusion]
  have hN : P.nilradicalInclusion (P.nilradicalLeviAd z X) =
      R.adjoint (z : G) (P.nilradicalInclusion X) := Subtype.ext rfl
  have hL : P.leviLieInclusion (P.leviGroup.adjoint z Y) =
      R.adjoint (z : G) (P.leviLieInclusion Y) := Subtype.ext rfl
  rw [hN, hL]
  abel

private def nilradicalPairing : LinearMap.BilinForm ℝ P.nilradical :=
  (involutionTraceForm R.dagger).compl₁₂ P.nilradical.subtype P.nilradical.subtype

private theorem nilradicalPairing_nondegenerate : P.nilradicalPairing.Nondegenerate := by
  have h (X : P.nilradical) (hX : P.nilradicalPairing X X = 0) : X = 0 := by
    apply Subtype.ext
    by_contra hn
    exact (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' hX
  exact ⟨fun X hX => h X (hX X), fun X hX => h X (hX X)⟩

private theorem nilradicalPairing_adjoint (z : P.leviSubgroup) (X Y : P.nilradical) :
    P.nilradicalPairing (P.nilradicalLeviAd (P.leviGroup.cartan z) X) Y =
      P.nilradicalPairing X (P.nilradicalLeviAd z⁻¹ Y) := by
  change involutionTraceForm R.dagger
      (unitConjugation (P.leviGroup.toUnits (P.leviGroup.cartan z)) (X : 𝔸)) (Y : 𝔸) =
    involutionTraceForm R.dagger (X : 𝔸) (unitConjugation (R.toUnits (z : G)⁻¹) (Y : 𝔸))
  rw [P.leviGroup.toUnits_cartan, P.leviGroup.cartanUnits_apply, P.leviGroup_dagger,
    P.leviGroup_toUnits_apply, map_inv, unitConjugation_apply, inv_inv,
    involutionTraceForm_mul_right, involutionTraceForm_mul_left]
  simp only [unitConjugation_apply, inv_inv, ← AlgebraInvolution.units_val,
    R.dagger.units_inv, R.dagger.units_units, mul_assoc]

private theorem charpoly_nilradicalLangLinear_cartan_inv (z : P.leviSubgroup) :
    (P.nilradicalLangLinear (P.leviGroup.cartan z)⁻¹).charpoly =
      (P.nilradicalLangLinear z).charpoly := by
  let e := P.nilradicalPairing.toDual P.nilradicalPairing_nondegenerate
  let T := P.nilradicalLangLinear z
  let U := P.nilradicalLangLinear (P.leviGroup.cartan z)⁻¹
  have he : e.conj U = T.dualMap := by
    ext f : 1
    obtain ⟨X, rfl⟩ := e.surjective f
    ext Y
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change P.nilradicalPairing (U X) Y = P.nilradicalPairing X (T Y)
    simp only [U, T, nilradicalLangLinear, inv_inv, LinearMap.sub_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply, map_sub, P.nilradicalPairing_adjoint]
  have hd : T.dualMap.charpoly = T.charpoly := by
    let b := Module.finBasis ℝ P.nilradical
    rw [← LinearMap.charpoly_toMatrix T b, ← LinearMap.charpoly_toMatrix T.dualMap b.dualBasis]
    simp [LinearMap.dualMap_def, LinearMap.toMatrix_transpose, Matrix.charpoly_transpose]
  exact (e.charpoly_conj U).symm.trans (he ▸ hd)

/-- The characteristic polynomial of `Ad(z) - 1` is the product over the Levi and the two
nilradical summands. The opposite nilradical has the characteristic polynomial of
`Ad(z⁻¹) - 1` on the nilradical. -/
theorem charpoly_adjointDifference_levi (z : P.leviSubgroup) :
    (R.adjointDifference (z : G)).charpoly =
      (P.nilradicalLangLinear z⁻¹).charpoly *
        ((P.leviGroup.adjointDifference z).charpoly * (P.nilradicalLangLinear z).charpoly) := by
  rw [← P.adjointDifference_decomposition z, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap,
    LinearMap.charpoly_prodMap, P.charpoly_nilradicalLangLinear_cartan_inv]

private theorem nilradicalLangLinear_inv (z : P.leviSubgroup) :
    P.nilradicalLangLinear z⁻¹ = (-(P.nilradicalLeviAd z).toLinearMap).comp (P.nilradicalLangLinear z) := by
  ext X : 1
  have h : P.nilradicalLeviAd z (P.nilradicalLeviAd z⁻¹ X) = X := by
    apply Subtype.ext
    rw [P.coe_nilradicalLeviAd, P.coe_nilradicalLeviAd, Subgroup.coe_inv, map_inv,
      unitConjugation_apply_inv]
  simp only [nilradicalLangLinear, inv_inv, LinearMap.sub_apply, LinearEquiv.coe_coe,
    LinearMap.id_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_sub, h]
  abel

private theorem adjoint_leviRegularExp (X : P.leviGroup.lieAlgebra) :
    P.leviGroup.adjoint (leviRegularExp P) X = X := by
  apply Subtype.ext
  rw [P.leviGroup.coe_adjoint_apply, P.leviGroup_toUnits_apply, toUnits_leviRegularExp]
  apply unitConjugation_eq_self
  rw [P.coe_regularUnit]
  exact ((P.mem_leviLie.mp (P.mem_leviGroup_lieAlgebra.mp X.property)).2 _ P.regular_mem).symm.exp_left

private theorem eventually_det_nilradicalLangLinear_mul_pow_ne_zero (z : P.leviSubgroup) :
    ∀ᶠ m : ℕ in atTop, LinearMap.det (P.nilradicalLangLinear (z * leviRegularExp P ^ m)) ≠ 0 := by
  let b := Module.finBasis ℝ P.nilradical
  have h (X : P.nilradical) : Tendsto (fun m : ℕ =>
      P.nilradicalLangLinear (z * leviRegularExp P ^ m) X) atTop (𝓝 (-X)) := by
    have he (m : ℕ) :
        P.nilradicalLangLinear (z * leviRegularExp P ^ m) X =
          P.nilradicalLeviAd (leviRegularExp P ^ m)⁻¹ (P.nilradicalLeviAd z⁻¹ X) - X := by
      rw [nilradicalLangLinear, LinearMap.sub_apply, LinearMap.id_apply, mul_inv_rev]
      congr 1
      apply Subtype.ext
      simp only [LinearEquiv.coe_coe, P.coe_nilradicalLeviAd, Subgroup.coe_mul, map_mul]
      exact (unitConjugation_comp _ _ _).symm
    simpa only [he, zero_sub] using
      (tendsto_nilradicalLeviAd_regular P (P.nilradicalLeviAd z⁻¹ X)).sub_const X
  have ht : Tendsto (fun m : ℕ =>
      LinearMap.det (P.nilradicalLangLinear (z * leviRegularExp P ^ m))) atTop
        (𝓝 (LinearMap.det (-(LinearMap.id : Module.End ℝ P.nilradical)))) := by
    have hb : Tendsto (fun m i => P.nilradicalLangLinear (z * leviRegularExp P ^ m) (b i))
        atTop (𝓝 (fun i => -b i)) := tendsto_pi_nhds.mpr fun i => h (b i)
    let ι := Fin (finrank ℝ P.nilradical)
    have hc : Continuous (fun M : Matrix ι ι ℝ => M.det) := by
      simp only [Matrix.det_apply]
      fun_prop
    have he (f : Module.End ℝ P.nilradical) : LinearMap.toMatrix b b f = b.toMatrix (f ∘ b) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply, Function.comp_apply]
    simp_rw [← LinearMap.det_toMatrix b]
    simp_rw [he]
    exact (hc.comp b.continuous_toMatrix).continuousAt.tendsto.comp hb
  have hn : LinearMap.det (-(LinearMap.id : Module.End ℝ P.nilradical)) ≠ 0 := by
    rw [show -(LinearMap.id : Module.End ℝ P.nilradical) = (-1 : ℝ) • LinearMap.id from
      (neg_one_smul ℝ _).symm, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_ne_zero _ (by norm_num)
  exact ht.eventually (isOpen_ne.mem_nhds hn)

private theorem coeff_zero_ne_zero_of_det_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {T : Module.End ℝ E} (hT : T.det ≠ 0) : T.charpoly.coeff 0 ≠ 0 := by
  simpa only [LinearMap.det_eq_sign_charpoly_coeff, ne_eq, mul_eq_zero,
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero : (-1 : ℝ) ≠ 0), false_or] using hT

private theorem natTrailingDegree_adjointDifference_levi (z : P.leviSubgroup) :
    (R.adjointDifference (z : G)).charpoly.natTrailingDegree =
      (P.nilradicalLangLinear z⁻¹).charpoly.natTrailingDegree +
        ((P.leviGroup.adjointDifference z).charpoly.natTrailingDegree +
          (P.nilradicalLangLinear z).charpoly.natTrailingDegree) := by
  have hN := (LinearMap.charpoly_monic (P.nilradicalLangLinear z)).ne_zero
  have hL := (LinearMap.charpoly_monic (P.leviGroup.adjointDifference z)).ne_zero
  have hO := (LinearMap.charpoly_monic (P.nilradicalLangLinear z⁻¹)).ne_zero
  rw [P.charpoly_adjointDifference_levi z, natTrailingDegree_mul hO (mul_ne_zero hL hN),
    natTrailingDegree_mul hL hN]

private theorem levi_rank_le_natTrailingDegree (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup) :
    LieAlgebra.rank ℝ R.lieAlgebra ≤ (P.leviGroup.adjointDifference z).charpoly.natTrailingDegree := by
  obtain ⟨m, hm⟩ := (P.eventually_det_nilradicalLangLinear_mul_pow_ne_zero z).exists
  let w := z * leviRegularExp P ^ m
  have hA : P.leviGroup.adjointDifference w = P.leviGroup.adjointDifference z := by
    have h₀ : P.leviGroup.adjoint (leviRegularExp P) = 1 :=
      LinearEquiv.ext (P.adjoint_leviRegularExp)
    unfold RealReductiveGroup.adjointDifference
    simp only [w, map_mul, map_pow, h₀, one_pow, mul_one]
  have hinv : LinearMap.det (P.nilradicalLangLinear w⁻¹) ≠ 0 := by
    rw [P.nilradicalLangLinear_inv, LinearMap.det_comp]
    refine mul_ne_zero ?_ hm
    rw [← neg_one_smul ℝ, LinearMap.det_smul]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
    exact LinearMap.ker_eq_bot.mpr (P.nilradicalLeviAd w).injective
  have h := rank_le_natTrailingDegree_charpoly_adjointDifference R hR (w : G)
  rwa [P.natTrailingDegree_adjointDifference_levi w, hA,
    natTrailingDegree_eq_zero.mpr (.inr (coeff_zero_ne_zero_of_det_ne_zero (show
      LinearMap.det (P.nilradicalLangLinear w) ≠ 0 from hm))),
    natTrailingDegree_eq_zero.mpr (.inr (coeff_zero_ne_zero_of_det_ne_zero hinv)), zero_add, add_zero] at h

private theorem exists_levi_natTrailingDegree_eq_rank (hR : R.IsConnectedRealPoints) :
    ∃ z ∈ connectedComponent (1 : P.leviSubgroup),
      (P.leviGroup.adjointDifference z).charpoly.natTrailingDegree =
        LieAlgebra.rank ℝ R.lieAlgebra := by
  have hc (X : R.lieAlgebra) (hX : X ∈ P.splitLiePart)
      (Y : R.lieAlgebra) (hY : Y ∈ P.splitLiePart) : ⁅X, Y⁆ = 0 :=
    Subtype.ext (sub_eq_zero.mpr (P.commute (X : 𝔸) hX (Y : 𝔸) hY))
  have hd (X : R.lieAlgebra) (hX : X ∈ P.splitLiePart) : R.daggerLie X ∈ P.splitLiePart :=
    (show R.daggerLie X = X from Subtype.ext (P.dagger_eq X hX)).symm ▸ hX
  obtain ⟨t, ht, hPt⟩ := R.exists_cartan_of_abelian_of_dagger_stable hc hd
  obtain ⟨X, hX⟩ := R.cartanRegularElements_nonempty ht
  let : IsLieAbelian t := R.isLieAbelian_of_isCartanSubalgebra ht
  let Y : P.leviGroup.lieAlgebra := ⟨X, P.mem_leviGroup_lieAlgebra.mpr
    (P.mem_leviLie.mpr ⟨X.property, fun H hH => by
      let Z : R.lieAlgebra := ⟨H, P.splitPart_le hH⟩
      exact sub_eq_zero.mp (congrArg (fun U : t => ((U : R.lieAlgebra) : 𝔸))
        (trivial_lie_zero t t ⟨X, hX.1⟩ ⟨Z, hPt hH⟩))⟩)⟩
  obtain ⟨a, ha⟩ := (R.eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank
    (R.mem_lieRegularSet_of_mem_cartanRegularElements ht hX)).exists
  let z := P.leviGroup.exp (a • Y)
  refine ⟨z, P.leviGroup.exp_mem_connectedComponent_one _, le_antisymm ?_ (P.levi_rank_le_natTrailingDegree hR z)⟩
  have he : (z : G) = R.exp (a • X) := by
    apply R.toUnits_injective
    rw [← P.leviGroup_toUnits_apply z, P.leviGroup.toUnits_exp, R.toUnits_exp]
    rfl
  rw [← he, P.natTrailingDegree_adjointDifference_levi z] at ha
  omega

private theorem weylDiscriminant_levi_eq_coeff (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup) :
    P.leviGroup.weylDiscriminant z =
      (P.leviGroup.adjointDifference z).charpoly.coeff (LieAlgebra.rank ℝ R.lieAlgebra) := by
  classical
  unfold RealReductiveGroup.weylDiscriminant
  rw [P.leviGroup.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference]
  congr 1
  apply (Nat.find_eq_iff _).mpr
  constructor
  · obtain ⟨z, hz, he⟩ := P.exists_levi_natTrailingDegree_eq_rank hR
    refine ⟨z, hz, ?_⟩
    rw [P.leviGroup.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference, ← he,
      coeff_natTrailingDegree_ne_zero]
    exact (LinearMap.charpoly_monic _).ne_zero
  · rintro j hj ⟨z, _, hz⟩
    rw [P.leviGroup.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference] at hz
    exact hz (coeff_eq_zero_of_lt_natTrailingDegree (hj.trans_le (P.levi_rank_le_natTrailingDegree hR z)))

private theorem coeff_mul_of_le_natTrailingDegree (p q : ℝ[X]) {j : ℕ}
    (hj : j ≤ p.natTrailingDegree) : (p * q).coeff j = p.coeff j * q.coeff 0 := by
  rw [coeff_mul, Finset.sum_eq_single (j, 0)]
  · intro ⟨i, k⟩ hik hn
    have he : i + k = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hik
    have hi : i < j := by
      by_contra! h
      apply hn
      exact Prod.ext (by omega) (by omega)
    rw [coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le hj), zero_mul]
  · simp

private theorem abs_coeff_zero_charpoly {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (T : Module.End ℝ E) : |T.charpoly.coeff 0| = |T.det| := by
  rw [LinearMap.det_eq_sign_charpoly_coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem nilradicalLangJacobian_inv (z : P.leviSubgroup) :
    P.nilradicalLangJacobian z⁻¹ =
      Real.exp (2 * P.rho (P.splitCoord z)) * P.nilradicalLangJacobian z := by
  let s : P.inducingSubgroup := ⟨z, P.leviSubgroup_le_inducingSubgroup z.property⟩
  have hL : P.inducingLevi s = z := by
    apply Subtype.ext
    exact P.inducingLevi_eq z.property P.nilradicalSubgroup.one_mem (by simp [s])
  have hd : LinearMap.det (P.nilradicalLeviAd z).toLinearMap = P.nilradicalDet s := by
    rw [P.nilradicalDet_apply]
    congr 1
    ext X : 1
    apply Subtype.ext
    rw [LinearEquiv.coe_coe, P.coe_nilradicalLeviAd, P.coe_nilradicalAd_apply, R.ad_apply]
    rfl
  have hsq := P.nilradicalDet_sq s
  have hExp : Real.exp (4 * P.rho (P.splitCoord z)) =
      Real.exp (2 * P.rho (P.splitCoord z)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [hL, ← hd, hExp] at hsq
  have he := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  rw [abs_of_pos (Real.exp_pos _)] at he
  rw [nilradicalLangJacobian, nilradicalLangJacobian, P.nilradicalLangLinear_inv, LinearMap.det_comp,
    ← neg_one_smul ℝ, LinearMap.det_smul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, he]

/-- The absolute Weyl discriminant of a Levi element is the absolute Levi discriminant
times the square of the nilradical Lang Jacobian with the `e^ρ` factor from induction. -/
theorem abs_weylDiscriminant_levi (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup) :
    |R.weylDiscriminant (z : G)| =
      (P.nilradicalLangJacobian z * Real.exp (P.rho (P.splitCoord z))) ^ 2 *
        |P.leviGroup.weylDiscriminant z| := by
  rw [R.weylDiscriminant_eq_coeff_charpoly_adjointDifference_rank hR,
    P.weylDiscriminant_levi_eq_coeff hR, P.charpoly_adjointDifference_levi,
    mul_left_comm, coeff_mul_of_le_natTrailingDegree _ _ (P.levi_rank_le_natTrailingDegree hR z),
    mul_coeff_zero, abs_mul, abs_mul, abs_coeff_zero_charpoly, abs_coeff_zero_charpoly,
    ← nilradicalLangJacobian, ← nilradicalLangJacobian, P.nilradicalLangJacobian_inv, mul_pow]
  rw [← Real.exp_nat_mul]
  push_cast
  ring

/-- The discriminant ratio in the inducing integral, written without division. -/
theorem sqrt_abs_weylDiscriminant_levi (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup) :
    Real.sqrt |R.weylDiscriminant (z : G)| =
      (P.nilradicalLangJacobian z * Real.exp (P.rho (P.splitCoord z))) *
        Real.sqrt |P.leviGroup.weylDiscriminant z| := by
  have hn : 0 ≤ P.nilradicalLangJacobian z := abs_nonneg _
  rw [P.abs_weylDiscriminant_levi hR z, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg hn (Real.exp_pos _).le)]

end Langlands.RealReductive.ParabolicPair
