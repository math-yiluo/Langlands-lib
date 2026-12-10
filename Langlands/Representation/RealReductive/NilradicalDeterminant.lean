import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.RealReductive.ParabolicNilradicalContraction
import Langlands.Representation.RealReductive.InductionExtension

/-! # The determinant of the adjoint action of `Z_G(A) N` on the nilradical -/

noncomputable section

open Filter Module NormedSpace Langlands.LinearLieGroup
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

section Normed

variable {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The contracted subspace is closed under multiplication. -/
theorem mul_mem_contractionSpace {q : 𝔸ˣ} {x y : 𝔸} (hx : x ∈ contractionSpace q)
    (hy : y ∈ contractionSpace q) : x * y ∈ contractionSpace q := by
  rw [mem_contractionSpace] at hx hy ⊢
  simpa only [unitConjugation_mul, mul_zero] using hx.mul hy

variable [CompleteSpace 𝔸]

/-- If `h x - x h = μ x`, conjugation by `exp h` multiplies `x` by `e^μ`. -/
theorem unitConjugation_expUnit_eq_smul {h x : 𝔸} {μ : ℝ} (hx : h * x - x * h = μ • x) :
    unitConjugation (expUnit 𝔸 h) x = Real.exp μ • x := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hmul (y : 𝔸) (r : ℝ) : y * algebraMap ℝ 𝔸 r = r • y :=
    (Algebra.commute_algebraMap_right r y).eq.trans (Algebra.smul_def r y).symm
  have he := sub_eq_iff_eq_add.mp hx
  have hs : SemiconjBy x (h + algebraMap ℝ 𝔸 μ) h := by
    change x * (h + algebraMap ℝ 𝔸 μ) = h * x
    rw [mul_add, hmul, he, add_comm]
  have he' := hs.exp_right
  change x * exp (h + algebraMap ℝ 𝔸 μ) = exp h * x at he'
  rw [exp_add_of_commute' (Algebra.commute_algebraMap_right _ _),
    ← NormedSpace.map_exp (algebraMap ℝ 𝔸) (continuous_algebraMap ℝ 𝔸),
    ← Real.exp_eq_exp_ℝ, ← mul_assoc, hmul] at he'
  calc
    unitConjugation (expUnit 𝔸 h) x =
        (Real.exp μ • (x * (expUnit 𝔸 h : 𝔸))) * ↑(expUnit 𝔸 h)⁻¹ := by
      rw [unitConjugation_apply, coe_expUnit, ← he']
    _ = _ := by rw [smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]

end Normed

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

section Contraction

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Conjugation by an element of `Z_G(A) N_q` preserves the contracted subspace of
`q = exp H₀`. -/
theorem conj_mem_contractionSpace_of_mem_parabolicUnits {u : 𝔸ˣ} (hu : u ∈ P.parabolicUnits)
    {x : 𝔸} (hx : x ∈ contractionSpace P.regularUnit) :
    (u : 𝔸) * x * ((u⁻¹ : 𝔸ˣ) : 𝔸) ∈ contractionSpace P.regularUnit := by
  obtain ⟨z, hz, n, hn, rfl⟩ := P.mem_parabolicUnits_iff.mp hu
  have hw := (P.mem_contractUnits_iff_sub_one.mp hn).2
  have hw' := (P.mem_contractUnits_iff_sub_one.mp (P.contractUnits.inv_mem hn)).2
  have hnx : (n : 𝔸) * x * ((n⁻¹ : 𝔸ˣ) : 𝔸) ∈ contractionSpace P.regularUnit := by
    have e : (n : 𝔸) * x * ((n⁻¹ : 𝔸ˣ) : 𝔸) =
        x + ((n : 𝔸) - 1) * x + x * (((n⁻¹ : 𝔸ˣ) : 𝔸) - 1) +
          ((n : 𝔸) - 1) * x * (((n⁻¹ : 𝔸ˣ) : 𝔸) - 1) := by noncomm_ring
    rw [e]
    exact add_mem (add_mem (add_mem hx (mul_mem_contractionSpace hw hx))
      (mul_mem_contractionSpace hx hw'))
      (mul_mem_contractionSpace (mul_mem_contractionSpace hw hx) hw')
  have h1 := mul_mem_contractionSpace_of_commute hnx (P.commute_regularUnit_val hz)
  have h2 := mem_contractionSpace_mul_of_commute h1
    (P.commute_regularUnit_val (P.leviUnits.inv_mem hz))
  have e : ((z * n : 𝔸ˣ) : 𝔸) * x * (((z * n)⁻¹ : 𝔸ˣ) : 𝔸) =
      (z : 𝔸) * ((n : 𝔸) * x * ((n⁻¹ : 𝔸ˣ) : 𝔸)) * ((z⁻¹ : 𝔸ˣ) : 𝔸) := by
    simp only [Units.val_mul, mul_inv_rev, mul_assoc]
  rw [e]
  exact h2

/-- **`Ad(s)` preserves the nilradical** for `s ∈ Z_G(A) N`. -/
theorem ad_mem_nilradical {s : G} (hs : s ∈ P.inducingSubgroup) {X : 𝔸}
    (hX : X ∈ P.nilradical) : R.ad s X ∈ P.nilradical := by
  rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace] at hX ⊢
  refine ⟨?_, ?_⟩
  · rw [R.ad_apply]
    exact (R.adjoint s ⟨X, hX.1⟩).property
  · rw [R.ad_apply]
    exact P.conj_mem_contractionSpace_of_mem_parabolicUnits (Subgroup.mem_comap.mp hs) hX.2

/-- For `X ∈ 𝔞`, `Ad(exp X)` acts on `𝔤_β` by `e^{β(X)}`. -/
theorem ad_splitPartExp_of_mem_rootSpace (H : P.splitPart) {β : Module.Dual ℝ P.splitPart}
    {Y : 𝔸} (hY : Y ∈ P.rootSpace β) :
    R.ad (P.splitPartExp H : G) Y = Real.exp (β H) • Y := by
  rw [coe_splitPartExp, R.ad_apply, R.toUnits_exp]
  exact unitConjugation_expUnit_eq_smul ((P.mem_rootSpace.mp hY).2 H)

end Contraction

/-- `Ad(s)` restricted to the nilradical `𝔫`, for `s ∈ Z_G(A) N`. -/
def nilradicalAd (s : P.inducingSubgroup) : Module.End ℝ P.nilradical :=
  (R.ad (s : G)).restrict fun _ hX => P.ad_mem_nilradical s.2 hX

@[simp]
theorem coe_nilradicalAd_apply (s : P.inducingSubgroup) (X : P.nilradical) :
    (P.nilradicalAd s X : 𝔸) = R.ad (s : G) X :=
  rfl

theorem nilradicalAd_mul (s t : P.inducingSubgroup) :
    P.nilradicalAd (s * t) = P.nilradicalAd s * P.nilradicalAd t :=
  LinearMap.ext fun X => Subtype.ext (by
    simp only [coe_nilradicalAd_apply, Module.End.mul_apply, Subgroup.coe_mul]
    exact R.ad_mul _ _ _)

theorem nilradicalAd_one : P.nilradicalAd 1 = 1 :=
  LinearMap.ext fun X => Subtype.ext (by
    simp only [coe_nilradicalAd_apply, Module.End.one_apply, OneMemClass.coe_one]
    exact R.ad_one _)

/-- **The character `s ↦ det(Ad(s)|𝔫)`** of `Z_G(A) N`. -/
def nilradicalDet : P.inducingSubgroup →* ℝ where
  toFun s := LinearMap.det (P.nilradicalAd s)
  map_one' := by rw [nilradicalAd_one, map_one]
  map_mul' s t := by rw [nilradicalAd_mul, map_mul]

theorem nilradicalDet_apply (s : P.inducingSubgroup) :
    P.nilradicalDet s = LinearMap.det (P.nilradicalAd s) :=
  rfl

theorem continuous_nilradicalDet : Continuous P.nilradicalDet := by
  have := IsModuleTopology.isTopologicalRing ℝ 𝔸
  classical
  let b := Module.finBasis ℝ P.nilradical
  have h : (P.nilradicalDet : P.inducingSubgroup → ℝ) =
      fun s => (LinearMap.toMatrix b b (P.nilradicalAd s)).det :=
    funext fun s => (LinearMap.det_toMatrix b _).symm
  rw [h]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [LinearMap.toMatrix_apply]
  have hu : Continuous fun s : P.inducingSubgroup => R.toUnits (s : G) :=
    R.isEmbedding.continuous.comp continuous_subtype_val
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (b.coord i)
  have hc : Continuous ψ := IsModuleTopology.continuous_of_linearMap ψ
  have hfun : (fun s : P.inducingSubgroup => b.repr (P.nilradicalAd s (b j)) i) =
      fun s : P.inducingSubgroup => ψ (R.ad (s : G) (b j)) := by
    funext s
    rw [← coe_nilradicalAd_apply]
    exact (LinearMap.congr_fun hψ _).symm
  rw [hfun]
  simp only [R.ad_apply]
  exact hc.comp (((Units.continuous_val.comp hu).mul continuous_const).mul
    (Units.continuous_coe_inv.comp hu))

/-- `det(Ad(n)|𝔫) = 1` for `n ∈ N`: the character is invariant under conjugation by
`q = exp H₀`, and `q^{-m} n q^m → 1`. -/
theorem nilradicalDet_eq_one (n : P.inducingSubgroup) (hn : (n : G) ∈ P.nilradicalSubgroup) :
    P.nilradicalDet n = 1 := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have hg₀ : R.exp P.regularLie ∈ P.inducingSubgroup :=
    P.leviSubgroup_le_inducingSubgroup
      (P.splitSubgroup_le_leviSubgroup (P.exp_mem_splitSubgroup P.regular_mem))
  let a : P.inducingSubgroup := ⟨R.exp P.regularLie, hg₀⟩
  have hconst : ∀ m : ℕ, P.nilradicalDet ((a ^ m)⁻¹ * n * a ^ m) = P.nilradicalDet n := by
    intro m
    rw [map_mul, map_mul, mul_comm (P.nilradicalDet _) (P.nilradicalDet n), mul_assoc,
      ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hq : R.toUnits (a : G) = P.regularUnit := R.toUnits_exp _
  have hcontr := (mem_contractionSubgroup.mp
    (P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn)).2
  have he : Topology.IsEmbedding fun s : P.inducingSubgroup => R.toUnits (s : G) :=
    R.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hpt : ∀ m : ℕ, R.toUnits (((a ^ m)⁻¹ * n * a ^ m : P.inducingSubgroup) : G) =
      MulAut.conj (P.regularUnit ^ m)⁻¹ (R.toUnits (n : G)) := by
    intro m
    rw [MulAut.conj_apply, inv_inv]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, SubgroupClass.coe_pow, map_mul, map_inv,
      map_pow, hq]
  have hT : Tendsto (fun m : ℕ => (a ^ m)⁻¹ * n * a ^ m) atTop (𝓝 1) := by
    rw [he.tendsto_nhds_iff]
    simp only [Function.comp_def, hpt, OneMemClass.coe_one, map_one]
    exact hcontr
  have hT' := (P.continuous_nilradicalDet.tendsto 1).comp hT
  simp only [Function.comp_def, hconst, map_one] at hT'
  exact tendsto_const_nhds_iff.mp hT'

/-- `det(Ad(m)|𝔫)² = 1` for `m ∈ M`, by the definition of `M = ⁰Z_G(A)` (Wallach 1988, §2.2.2,
printed p. 48). -/
theorem nilradicalDet_sq_eq_one (m : P.inducingSubgroup) (hm : (m : G) ∈ P.zeroLeviSubgroup) :
    P.nilradicalDet m ^ 2 = 1 := by
  obtain ⟨hz, hχ⟩ := hm
  let c' : P.leviSubgroup →* ℝ :=
    P.nilradicalDet.comp (Subgroup.inclusion P.leviSubgroup_le_inducingSubgroup)
  have hc' : Continuous c' :=
    P.continuous_nilradicalDet.comp
      (continuous_subtype_val.subtype_mk fun x => P.leviSubgroup_le_inducingSubgroup x.2)
  let χ : P.leviSubgroup →* ℝˣ := c'.toHomUnits
  have hχc : Continuous χ := by
    refine Units.continuous_iff.2 ⟨hc', ?_⟩
    have e : (fun z => (((χ z)⁻¹ : ℝˣ) : ℝ)) = fun z => c' z⁻¹ := funext fun z => by
      rw [← map_inv]
      rfl
    rw [e]
    exact hc'.comp continuous_inv
  have h := congrArg Units.val (hχ χ hχc)
  rw [Units.val_pow_eq_pow_val, MonoidHom.coe_toHomUnits, Units.val_one] at h
  exact h

/-- `det(Ad(exp H)|𝔫) = e^{2ρ(H)}` for `H ∈ 𝔞` (Wallach 1988, §2.4.1, printed pp. 60–61). -/
theorem nilradicalDet_splitPartExp (H : P.splitPart) :
    P.nilradicalDet ⟨(P.splitPartExp H : G),
      P.leviSubgroup_le_inducingSubgroup (P.splitPartExp H).2⟩ = Real.exp (2 * P.rho H) := by
  classical
  have : Fintype P.positiveRoots := P.positiveRoots_finite.fintype
  have hind : iSupIndep fun β : P.positiveRoots => P.rootSpace β :=
    P.iSupIndep_rootSpace.comp Subtype.val_injective
  have hint := DirectSum.isInternal_biSup_submodule_of_iSupIndep (A := P.rootSpace)
    P.positiveRoots hind
  let v := fun i : P.positiveRoots =>
    Module.finBasis ℝ ((P.rootSpace i).comap (⨆ i ∈ P.positiveRoots, P.rootSpace i).subtype)
  let b : Basis _ ℝ P.nilradical := hint.collectedBasis v
  have hact : ∀ x, P.nilradicalAd ⟨(P.splitPartExp H : G),
      P.leviSubgroup_le_inducingSubgroup (P.splitPartExp H).2⟩ (b x) =
        Real.exp ((x.1 : Module.Dual ℝ P.splitPart) H) • b x := by
    intro x
    have hmem : ((b x : P.nilradical) : 𝔸) ∈ P.rootSpace x.1 := hint.collectedBasis_mem v x
    exact Subtype.ext (by
      rw [coe_nilradicalAd_apply, Submodule.coe_smul]
      exact P.ad_splitPartExp_of_mem_rootSpace H hmem)
  rw [nilradicalDet_apply, ← LinearMap.det_toMatrix b]
  have hdiag : LinearMap.toMatrix b b (P.nilradicalAd ⟨(P.splitPartExp H : G),
      P.leviSubgroup_le_inducingSubgroup (P.splitPartExp H).2⟩) =
        Matrix.diagonal fun x => Real.exp ((x.1 : Module.Dual ℝ P.splitPart) H) := by
    ext x y
    rw [LinearMap.toMatrix_apply, hact, map_smul, b.repr_self, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  rw [hdiag, Matrix.det_diagonal, Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdim : ∀ i : P.positiveRoots,
      Module.finrank ℝ ((P.rootSpace i).comap (⨆ i ∈ P.positiveRoots, P.rootSpace i).subtype) =
        Module.finrank ℝ (P.rootSpace i) := fun i =>
    (Submodule.comapSubtypeEquivOfLe (le_biSup P.rootSpace i.2)).finrank_eq
  simp only [hdim, ← Real.exp_nat_mul, ← Real.exp_sum]
  congr 1
  rw [P.rho_apply, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  exact (Finset.sum_subtype _ (fun β => P.positiveRoots_finite.mem_toFinset)
    (fun β => (finrank ℝ (P.rootSpace β) : ℝ) * β H)).symm

/-- **`det(Ad(s)|𝔫)² = e^{4ρ(H(s))}`** for `s ∈ Z_G(A) N`, where `H(s) ∈ 𝔞` is the
`𝔞`-coordinate of the `Z_G(A)`-component of `s`. -/
theorem nilradicalDet_sq (s : P.inducingSubgroup) :
    P.nilradicalDet s ^ 2 = Real.exp (4 * P.rho (P.splitCoord (P.inducingLevi s))) := by
  obtain ⟨z, hz, n, hn, hzn⟩ := P.exists_eq_mul_of_mem_inducingSubgroup s.2
  have hL : P.inducingLevi s = ⟨z, hz⟩ := Subtype.ext (P.inducingLevi_eq hz hn hzn)
  have hs : s = ⟨z, P.leviSubgroup_le_inducingSubgroup hz⟩ *
      ⟨n, P.nilradicalSubgroup_le_inducingSubgroup hn⟩ := Subtype.ext hzn.symm
  rw [hL, hs, map_mul,
    P.nilradicalDet_eq_one ⟨n, P.nilradicalSubgroup_le_inducingSubgroup hn⟩ hn, mul_one]
  set H := P.splitCoord ⟨z, hz⟩
  have hdec : (⟨z, P.leviSubgroup_le_inducingSubgroup hz⟩ : P.inducingSubgroup) =
      ⟨(P.zeroLeviPart ⟨z, hz⟩ : G), P.leviSubgroup_le_inducingSubgroup
        (P.zeroLeviPart ⟨z, hz⟩).2.1⟩ *
      ⟨(P.splitPartExp H : G), P.leviSubgroup_le_inducingSubgroup (P.splitPartExp H).2⟩ :=
    Subtype.ext (P.zeroLeviPart_mul_splitPartExp ⟨z, hz⟩).symm
  rw [hdec, map_mul, mul_pow, P.nilradicalDet_sq_eq_one _ (P.zeroLeviPart ⟨z, hz⟩).2, one_mul,
    P.nilradicalDet_splitPartExp, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end ParabolicPair

end Langlands.RealReductive
