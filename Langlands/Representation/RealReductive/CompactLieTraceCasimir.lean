import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.NoncompactTensorCasimir

/-! # The trace Casimir of the complexified compact Lie algebra -/

noncomputable section

open scoped TensorProduct
open private regularTrace_dagger from
  Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "L" => R.complexLieAlgebra
local notation "K" => R.kAlgebra

/-- The complexified compact Lie algebra is the fixed algebra of the complex
Cartan involution. -/
theorem mem_kAlgebra_iff_complexLieCartan {X : L} :
    X ∈ K ↔ R.complexLieCartan X = X := by
  constructor
  · intro hX
    change X ∈ R.kAlgebra.toSubmodule at hX
    rw [R.kAlgebra_toSubmodule_eq_span] at hX
    induction hX using Submodule.span_induction with
    | mem _ hY =>
      obtain ⟨Y, hY, rfl⟩ := hY
      change R.complexLieCartan ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y
      rw [R.complexLieCartan_tmul, R.mem_realKAlgebra_iff_lieCartan.mp hY]
    | zero => exact map_zero R.complexLieCartan
    | add _ _ _ _ hx hy => rw [map_add, hx, hy]
    | smul a _ _ hx => rw [map_smul, hx]
  · intro hX
    obtain ⟨Y, Z, rfl⟩ := R.exists_eq_one_tmul_add_I_tmul X
    have hY := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hX
    have hZ := congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hX
    simp only [map_add, complexLieCartan_tmul, complexLieAlgebraCoefficient_tmul] at hY hZ
    change (1 : ℝ) • R.lieCartan Y + (0 : ℝ) • R.lieCartan Z = (1 : ℝ) • Y + (0 : ℝ) • Z at hY
    change (0 : ℝ) • R.lieCartan Y + (1 : ℝ) • R.lieCartan Z = (0 : ℝ) • Y + (1 : ℝ) • Z at hZ
    simp only [zero_smul, one_smul, zero_add, add_zero] at hY hZ
    exact R.kAlgebra.add_mem
      (Submodule.tmul_mem_baseChange_of_mem _ (R.mem_realKAlgebra_iff_lieCartan.mpr hY))
      (Submodule.tmul_mem_baseChange_of_mem _ (R.mem_realKAlgebra_iff_lieCartan.mpr hZ))

/-- From a basis of Cartan eigenvectors, the vectors of eigenvalue `1` give
a basis of the complexified compact Lie algebra. -/
theorem exists_basis_kAlgebra_of_cartanEigenbasis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ L) (p : ι → Prop)
    (hp : ∀ i, p i → R.complexLieCartan (b i) = b i)
    (hn : ∀ i, ¬p i → R.complexLieCartan (b i) = -b i) :
    ∃ c : Module.Basis {i // p i} ℂ K, ∀ i, (c i : L) = b i := by
  classical
  let c (i : {i // p i}) : K := ⟨b i, R.mem_kAlgebra_iff_complexLieCartan.mpr (hp i i.2)⟩
  have hli : LinearIndependent ℂ c :=
    LinearIndependent.of_comp R.kAlgebra.incl.toLinearMap
      (b.linearIndependent.comp Subtype.val Subtype.val_injective)
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range c) := by
    intro x _
    have hx := R.mem_kAlgebra_iff_complexLieCartan.mp x.2
    have hz (i : ι) (hi : ¬p i) : b.repr (x : L) i = 0 := by
      have hcoord :
          (b.coord i).comp (R.complexLieCartan : L →ₗ[ℂ] L) = -(b.coord i) := by
        apply b.ext
        intro j
        change b.coord i (R.complexLieCartan (b j)) = -(b.coord i (b j))
        by_cases hij : i = j
        · subst j
          rw [hn i hi, map_neg]
        · by_cases hj : p j
          · simp [hp j hj, Module.Basis.coord_apply, Ne.symm hij]
          · rw [hn j hj, map_neg]
      have h := LinearMap.congr_fun hcoord (x : L)
      change b.repr (R.complexLieCartan (x : L)) i = -(b.repr (x : L) i) at h
      rw [hx] at h
      exact CharZero.eq_neg_self_iff.mp h
    have hmap : (x : L) ∈ (Submodule.span ℂ (Set.range c)).map R.kAlgebra.incl.toLinearMap := by
      rw [← b.sum_repr (x : L)]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : p i
      · exact Submodule.smul_mem _ _ ⟨c ⟨i, hi⟩, Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩, rfl⟩
      · rw [hz i hi, zero_smul]
        exact Submodule.zero_mem _
    obtain ⟨y, hy, heq⟩ := hmap
    exact (show y = x from Subtype.ext heq) ▸ hy
  exact ⟨Module.Basis.mk hli hsp, fun i => congrArg Subtype.val (Module.Basis.mk_apply hli hsp i)⟩

private theorem complexDagger_mem_kAlgebra {X : L} (hX : X ∈ K) :
    R.complexDagger X ∈ K := by
  obtain ⟨T, rfl⟩ := hX
  induction T using TensorProduct.inductionOn with
  | tmul z Y =>
    have hY : R.daggerLie (Y : R.lieAlgebra) = -(Y : R.lieAlgebra) :=
      Subtype.ext (R.mem_realKAlgebra.mp Y.2)
    rw [LinearMap.baseChange_tmul, complexDagger_tmul]
    change (starRingEnd ℂ) z ⊗ₜ[ℝ] R.daggerLie (Y : R.lieAlgebra) ∈ K
    rw [hY]
    exact Submodule.tmul_mem_baseChange_of_mem _ (R.realKAlgebra.neg_mem Y.2)
  | add T U hT hU => simpa only [map_add] using R.kAlgebra.add_mem hT hU

/-- The restriction to the compact Lie algebra of the trace form on the
ambient Lie algebra. -/
def kAlgebraTraceForm : LinearMap.BilinForm ℂ K :=
  R.complexTraceForm.restrict R.kAlgebra.toSubmodule

theorem kAlgebraTraceForm_nondegenerate : R.kAlgebraTraceForm.Nondegenerate := by
  have hleft (X : K) (hX : ∀ Y : K, R.kAlgebraTraceForm X Y = 0) : X = 0 := by
    by_contra hn
    have hn' : (X : L) ≠ 0 := fun h => hn (Subtype.ext h)
    exact R.complexTraceForm_complexDagger_ne_zero hn'
      (hX ⟨R.complexDagger X, R.complexDagger_mem_kAlgebra X.2⟩)
  exact ⟨hleft, fun Y hY => hleft Y fun X => (R.complexTraceForm_comm Y X).trans (hY X)⟩

theorem kAlgebraTraceForm_invariant (X Y Z : K) :
    R.kAlgebraTraceForm ⁅X, Y⁆ Z = R.kAlgebraTraceForm X ⁅Y, Z⁆ :=
  R.complexTraceForm_invariant X Y Z

/-- The compact Casimir for the restriction of the ambient trace form. -/
def kAlgebraTraceCasimir : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ K) :=
  Langlands.Algebra.LieCasimir.centralCasimir R.kAlgebraTraceForm
    R.kAlgebraTraceForm_nondegenerate R.kAlgebraTraceForm_invariant

/-- The compact squares in an adapted orthonormal basis give the action
of the compact trace Casimir. -/
theorem lift_compactTraceCasimirSummand_eq {V : Type w} [AddCommGroup V] [Module ℂ V]
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (sgn : Fin N → ℝ)
    (hY : ∀ i j, R.lieTraceForm (Y i) (Y j) = if i = j then 1 else 0)
    (hsgn : ∀ i, (sgn i = 1 ∧ Y i ∈ R.pSpace) ∨ (sgn i = -1 ∧ Y i ∈ R.realKAlgebra)) :
    UniversalEnvelopingAlgebra.lift ℂ d (R.compactTraceCasimirSummand Y sgn) =
      UniversalEnvelopingAlgebra.lift ℂ (d.comp R.kAlgebra.incl) R.kAlgebraTraceCasimir := by
  classical
  let b := Y.baseChange ℂ
  let p (i : Fin N) := sgn i = -1
  have hb (i : Fin N) : b i = (1 : ℂ) ⊗ₜ[ℝ] Y i :=
    Module.Basis.baseChange_apply ℂ Y i
  have hreal (i : Fin N) (hi : p i) : Y i ∈ R.realKAlgebra := by
    rcases hsgn i with h | h
    · have h' : (1 : ℝ) = -1 := h.1.symm.trans hi
      norm_num at h'
    · exact h.2
  obtain ⟨c, hc⟩ := R.exists_basis_kAlgebra_of_cartanEigenbasis b p
    (fun i hi => by
      rw [hb, complexLieCartan_tmul, R.mem_realKAlgebra_iff_lieCartan.mp (hreal i hi)])
    (fun i hi => by
      rcases hsgn i with h | h
      · rw [hb, complexLieCartan_tmul, R.mem_pSpace_iff_lieCartan.mp h.2, TensorProduct.tmul_neg]
      · exact (hi h.1).elim)
  have hpair (i j : {i // p i}) :
      (-2 : ℝ) * R.lieAlgebraTraceForm (Y i) (Y j) = if j = i then 1 else 0 := by
    have hβ : involutionInvariantForm R.dagger (Y i) (Y j) =
        2 * R.lieAlgebraTraceForm (Y i) (Y j) := by
      rw [involutionInvariantForm, ← R.dagger.apply_mul, regularTrace_dagger R,
        R.lieAlgebraTraceForm_apply, two_mul]
    have hdag : R.dagger (Y i : A) = (-1 : ℝ) • (Y i : A) := by
      rw [neg_one_smul]
      exact R.mem_realKAlgebra.mp (hreal i i.2)
    have h := involutionTraceForm_eq_mul_invariantForm R.dagger
      (by norm_num : (-1 : ℝ) * -1 = 1) hdag (Y j)
    change R.lieTraceForm (Y i) (Y j) = _ at h
    calc
      _ = (-1 : ℝ) * (2 * R.lieAlgebraTraceForm (Y i) (Y j)) := by ring
      _ = _ := by
        rw [← hβ, ← h, hY]
        exact if_congr (Subtype.val_inj.trans eq_comm) rfl rfl
  have hdual : R.kAlgebraTraceForm.dualBasis R.kAlgebraTraceForm_nondegenerate c =
      fun i => (-2 : ℂ) • c i := by
    apply (LinearMap.BilinForm.dualBasis_eq_iff _ _ _).mpr
    intro i j
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    change (-2 : ℂ) * R.complexTraceForm (c i : L) (c j : L) = _
    rw [hc i, hc j, hb, hb, R.complexTraceForm_tmul, mul_one]
    have hcast : ((-2 * R.lieAlgebraTraceForm (Y i) (Y j) : ℝ) : ℂ) =
        if j = i then 1 else 0 := by
      rw [hpair]
      split_ifs <;> norm_num
    simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.real_smul, mul_one] using hcast
  rw [kAlgebraTraceCasimir, Langlands.Algebra.LieCasimir.centralCasimir_eq_sum
    R.kAlgebraTraceForm R.kAlgebraTraceForm_nondegenerate R.kAlgebraTraceForm_invariant c]
  have hc' (i : {i // p i}) : R.kAlgebra.incl (c i) = (1 : ℂ) ⊗ₜ[ℝ] Y i :=
    (hc i).trans (hb i)
  simp only [compactTraceCasimirSummand, casimir, map_smul, map_sum, map_mul,
    UniversalEnvelopingAlgebra.lift_ι_apply, hdual, LieHom.comp_apply, hc',
    mul_smul_comm, Finset.smul_sum]
  rw [← Finset.subtype_univ p, Finset.sum_subtype_eq_sum_filter
    (fun i : Fin N => (-2 : ℂ) • (d ((1 : ℂ) ⊗ₜ[ℝ] Y i) * d ((1 : ℂ) ⊗ₜ[ℝ] Y i))),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : p i <;> simp [p, hi]

end Langlands.RealReductive.RealReductiveGroup
