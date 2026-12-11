import Langlands.Algebra.HarishChandra.CartanThroughElement
import Langlands.Representation.RealReductive.JacquetModuleHighestWeight

/-! # A split Cartan subalgebra adapted to a parabolic pair

The operator `ad H₀` of the regular element `H₀` of a parabolic pair is diagonalizable on
`𝔤_ℂ` with real eigenvalues, and the complexified nilradical `𝔫_ℂ` is the sum of its
eigenspaces for the positive eigenvalues. Hence `H₀` lies in a Cartan subalgebra `𝔥` of `𝔤_ℂ`;
if `𝔥` is split, a real-regular `Y ∈ 𝔥` dominant for `H₀` makes `𝔥` and every root vector of
a root with positive real part at `Y` normalize `𝔫_ℂ`. These are the hypotheses on `𝔥` and
`Y` of `GKModule.wellFounded_jacquetSubmodules_of_splitCartan`, which therefore gives both
chain conditions on the `𝔤_ℂ`-stable subspaces of the Jacquet module as soon as every Cartan
subalgebra of `𝔤_ℂ` is split and the central characters of the mirror Verma right ideals
have finite fibres. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra LieModule Polynomial

universe u v w

section Eigenvectors

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- A polynomial in `f` acts on a vector `x` with `f x = a • x` as the scalar `p(a)`. -/
theorem aeval_apply_of_apply_eq_smul {f : Module.End K V} {a : K} {x : V} (hx : f x = a • x)
    (p : K[X]) : aeval f p x = p.eval a • x := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, smul_zero]
  · exact Module.End.aeval_apply_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hx, h0⟩)

end Eigenvectors

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

section Bracket

/-! The bracket `⁅E, y⁆` of two elements of `𝔤_ℂ = ℂ ⊗ 𝔤` elaborates to the bracket instance of
`LieAlgebra.ExtendScalars` on the tensor product, which Mathlib's bracket lemmas do not match
syntactically; these restatements are proved by unfolding. -/

theorem complexLieAlgebra_lie_add (E y z : R.complexLieAlgebra) :
    ⁅E, y + z⁆ = ⁅E, y⁆ + ⁅E, z⁆ :=
  lie_add (L := R.complexLieAlgebra) (M := R.complexLieAlgebra) E y z

theorem complexLieAlgebra_lie_zero (E : R.complexLieAlgebra) :
    ⁅E, (0 : R.complexLieAlgebra)⁆ = 0 :=
  lie_zero (L := R.complexLieAlgebra) (M := R.complexLieAlgebra) E

theorem complexLieAlgebra_add_lie (E F y : R.complexLieAlgebra) :
    ⁅E + F, y⁆ = ⁅E, y⁆ + ⁅F, y⁆ :=
  add_lie (L := R.complexLieAlgebra) (M := R.complexLieAlgebra) E F y

theorem complexLieAlgebra_zero_lie (y : R.complexLieAlgebra) :
    ⁅(0 : R.complexLieAlgebra), y⁆ = 0 :=
  zero_lie (L := R.complexLieAlgebra) (M := R.complexLieAlgebra) y

theorem complexLieAlgebra_smul_lie (c : ℂ) (E y : R.complexLieAlgebra) :
    ⁅c • E, y⁆ = c • ⁅E, y⁆ :=
  smul_lie (R := ℂ) (L := R.complexLieAlgebra) (M := R.complexLieAlgebra) c E y

theorem complexLieAlgebra_lie_smul (c : ℂ) (E y : R.complexLieAlgebra) :
    ⁅E, c • y⁆ = c • ⁅E, y⁆ :=
  lie_smul (R := ℂ) (L := R.complexLieAlgebra) (M := R.complexLieAlgebra) c E y

end Bracket

namespace ParabolicPair

/-- **Induction over the eigenvectors of `ad H₀`.** A property of elements of `𝔤_ℂ` that holds
for `0`, is closed under addition and holds for `c ⊗ x` whenever `x` is an eigenvector of
`ad H₀` on `𝔤` holds everywhere, since `ad H₀` is diagonalizable on `𝔤`. -/
theorem complexLieAlgebra_induction (P : ParabolicPair R) {motive : R.complexLieAlgebra → Prop}
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a + b))
    (tmul : ∀ (c : ℂ) (μ : ℝ) (x : R.lieAlgebra),
      x ∈ (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ → motive (c ⊗ₜ[ℝ] x))
    (z : R.complexLieAlgebra) : motive z := by
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    have hx : x ∈ ⨆ μ : ℝ, (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ := by
      rw [R.iSup_eigenspace_ad_eq_top (R.mem_pSpace.mpr P.dagger_regular)]
      exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun x => motive (c ⊗ₜ[ℝ] x)) hx
      (fun μ x hx => tmul c μ x hx) ?_ ?_
    · rw [TensorProduct.tmul_zero]
      exact zero
    · intro x y hx hy
      rw [TensorProduct.tmul_add]
      exact add _ _ hx hy
  | add a b ha hb => exact add a b ha hb

/-- `c ⊗ x` is an eigenvector of `ad H₀` on `𝔤_ℂ` with the eigenvalue of `x` on `𝔤`. -/
theorem regularComplex_lie_tmul (P : ParabolicPair R) (c : ℂ) {μ : ℝ} {x : R.lieAlgebra}
    (hx : x ∈ (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ) :
    ⁅P.regularComplex, c ⊗ₜ[ℝ] x⁆ = (μ : ℂ) • (c ⊗ₜ[ℝ] x : R.complexLieAlgebra) := by
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hx
  rw [ParabolicPair.regularComplex, LieAlgebra.ExtendScalars.bracket_tmul, hx, one_mul,
    TensorProduct.tmul_smul, Complex.coe_smul]
  rfl

/-- A polynomial in `ad H₀` acts on `c ⊗ x` as its value at the eigenvalue of `x`. -/
theorem aeval_ad_regularComplex_tmul (P : ParabolicPair R) (p : ℂ[X]) (c : ℂ) {μ : ℝ}
    {x : R.lieAlgebra} (hx : x ∈ (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ) :
    aeval (LieAlgebra.ad ℂ R.complexLieAlgebra P.regularComplex) p (c ⊗ₜ[ℝ] x) =
      p.eval (μ : ℂ) • (c ⊗ₜ[ℝ] x : R.complexLieAlgebra) :=
  aeval_apply_of_apply_eq_smul (P.regularComplex_lie_tmul c hx) p

/-- The eigenvalue of a nonzero eigenvector of `ad H₀` lies in the finite set of eigenvalues. -/
theorem mem_eigenvalues_of_mem_eigenspace (P : ParabolicPair R) {μ : ℝ} {x : R.lieAlgebra}
    (hx : x ∈ (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ) (h0 : x ≠ 0) :
    μ ∈ (Module.End.finite_hasEigenvalue
      (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie)).toFinset := by
  rw [Set.Finite.mem_toFinset]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨hx, h0⟩)

/-- **`ad H₀` is semisimple on `𝔤_ℂ`**, in the form `ker (ad H₀)² = ker ad H₀`: the polynomial
`t · ∏_{μ ≠ 0} (t - μ)` over the nonzero eigenvalues `μ` of `ad H₀` on `𝔤` kills `ad H₀`. -/
theorem regularComplex_lie_eq_zero_of_lie_lie (P : ParabolicPair R) (y : R.complexLieAlgebra)
    (hy : ⁅P.regularComplex, ⁅P.regularComplex, y⁆⁆ = 0) : ⁅P.regularComplex, y⁆ = 0 := by
  classical
  let D := LieAlgebra.ad ℂ R.complexLieAlgebra P.regularComplex
  have hD : ∀ z, D z = ⁅P.regularComplex, z⁆ := fun z => rfl
  let M := (Module.End.finite_hasEigenvalue
    (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie)).toFinset.filter (· ≠ 0)
  set q : ℂ[X] := ∏ μ ∈ M, (X - C (μ : ℂ)) with hq
  have hqX : ∀ z, aeval D (q * X) z = 0 := by
    intro z
    refine P.complexLieAlgebra_induction (motive := fun z => aeval D (q * X) z = 0) ?_ ?_ ?_ z
    · exact map_zero _
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]
    · intro c μ x hx
      rw [P.aeval_ad_regularComplex_tmul _ c hx]
      by_cases hx0 : x = 0
      · rw [hx0, TensorProduct.tmul_zero, smul_zero]
      by_cases hμ : μ = 0
      · rw [eval_mul, eval_X, hμ, Complex.ofReal_zero, mul_zero, zero_smul]
      · have hμM : μ ∈ M :=
          Finset.mem_filter.mpr ⟨P.mem_eigenvalues_of_mem_eigenspace hx hx0, hμ⟩
        rw [eval_mul, hq, eval_prod,
          Finset.prod_eq_zero hμM (by rw [eval_sub, eval_X, eval_C, sub_self]), zero_mul,
          zero_smul]
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, hq, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun μ hμ => ?_
    rw [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero, Complex.ofReal_ne_zero]
    exact (Finset.mem_filter.mp hμ).2
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := q)
  have hqr : q = C (q.coeff 0) + r * X := by
    rw [mul_comm r X, ← hr, add_sub_cancel]
  have hDD : D (D y) = 0 := by
    rw [hD, hD]
    exact hy
  have h1 := hqX y
  rw [map_mul, Module.End.mul_apply, aeval_X, hqr, map_add, map_mul, aeval_C, aeval_X,
    LinearMap.add_apply, Module.End.mul_apply, Module.algebraMap_end_apply, hDD,
    LinearMap.map_zero, add_zero] at h1
  rw [← hD]
  exact (smul_eq_zero.mp h1).resolve_left hq0

/-- **Eigenvectors of `ad H₀` with eigenvalue of positive real part lie in `𝔫_ℂ`.** With
`p = ∏_{μ ≤ 0} (t - μ)` over the nonpositive eigenvalues of `ad H₀` on `𝔤`, `p(ad H₀)` maps
`𝔤_ℂ` into `𝔫_ℂ`, and acts on such an eigenvector `Z` by the nonzero scalar `p(a)`. -/
theorem mem_complexNilradical_of_lie_eq_smul (P : ParabolicPair R) {Z : R.complexLieAlgebra}
    {a : ℂ} (hZ : ⁅P.regularComplex, Z⁆ = a • Z) (ha : 0 < a.re) :
    Z ∈ P.complexNilradical := by
  classical
  let D := LieAlgebra.ad ℂ R.complexLieAlgebra P.regularComplex
  let M := (Module.End.finite_hasEigenvalue
    (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie)).toFinset.filter (· ≤ 0)
  set p : ℂ[X] := ∏ μ ∈ M, (X - C (μ : ℂ)) with hp
  have hpD : ∀ z, aeval D p z ∈ P.complexNilradical := by
    intro z
    refine P.complexLieAlgebra_induction
      (motive := fun z => aeval D p z ∈ P.complexNilradical) ?_ ?_ ?_ z
    · rw [map_zero]
      exact zero_mem _
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro c μ x hx
      rw [P.aeval_ad_regularComplex_tmul p c hx]
      by_cases hμ : 0 < μ
      · refine P.complexNilradical.smul_mem _ ?_
        exact Submodule.tmul_mem_baseChange_of_mem _ (P.mem_nilradical_of_mem_iwasawa
          (Submodule.mem_iSup_of_mem (⟨μ, hμ⟩ : {μ : ℝ // 0 < μ}) hx))
      · by_cases hx0 : x = 0
        · rw [hx0, TensorProduct.tmul_zero, smul_zero]
          exact zero_mem _
        · have hμM : μ ∈ M :=
            Finset.mem_filter.mpr ⟨P.mem_eigenvalues_of_mem_eigenspace hx hx0, not_lt.mp hμ⟩
          rw [hp, eval_prod,
            Finset.prod_eq_zero hμM (by rw [eval_sub, eval_X, eval_C, sub_self]), zero_smul]
          exact zero_mem _
  have hpa : p.eval a ≠ 0 := by
    rw [hp, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun μ hμ => ?_
    rw [eval_sub, eval_X, eval_C]
    intro h0
    have h1 := congrArg Complex.re h0
    rw [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h1
    have h2 := (Finset.mem_filter.mp hμ).2
    linarith
  have h1 := hpD Z
  rw [aeval_apply_of_apply_eq_smul (f := D) hZ p] at h1
  have h2 := P.complexNilradical.smul_mem (p.eval a)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hpa, one_smul] at h2

/-- **Eigenvectors of `ad H₀` with eigenvalue of nonnegative real part normalize `𝔫_ℂ`.** The
bracket of such an eigenvector with an eigenvector `c ⊗ x` of `𝔫_ℂ` (eigenvalue `μ > 0`) is
an eigenvector of `ad H₀` with eigenvalue of real part `> 0`. -/
theorem lie_mem_complexNilradical_of_lie_eq_smul (P : ParabolicPair R)
    {E : R.complexLieAlgebra} {c : ℂ} (hE : ⁅P.regularComplex, E⁆ = c • E) (hc : 0 ≤ c.re)
    {y : R.complexLieAlgebra} (hy : y ∈ P.complexNilradical) :
    ⁅E, y⁆ ∈ P.complexNilradical := by
  obtain ⟨a, rfl⟩ := hy
  induction a using TensorProduct.inductionOn with
  | tmul d n =>
    rw [LinearMap.baseChange_tmul]
    have hn := P.mem_iwasawa_of_mem_nilradical n.2
    refine Submodule.iSup_induction _
      (motive := fun t => ⁅E, d ⊗ₜ[ℝ] t⁆ ∈ P.complexNilradical) hn ?_ ?_ ?_
    · intro μ t ht
      refine P.mem_complexNilradical_of_lie_eq_smul (a := c + (μ.val : ℂ)) ?_ ?_
      · rw [leibniz_lie, hE, P.regularComplex_lie_tmul d ht, complexLieAlgebra_smul_lie,
          complexLieAlgebra_lie_smul, add_smul]
      · rw [Complex.add_re, Complex.ofReal_re]
        linarith [μ.2]
    · rw [TensorProduct.tmul_zero, complexLieAlgebra_lie_zero]
      exact zero_mem _
    · intro t₁ t₂ h₁ h₂
      rw [TensorProduct.tmul_add, complexLieAlgebra_lie_add]
      exact add_mem h₁ h₂
  | add a b ha hb =>
    rw [map_add, complexLieAlgebra_lie_add]
    exact add_mem ha hb

end ParabolicPair

namespace GKModule

/-- **Chain conditions on the Jacquet module from a split Cartan subalgebra.** If every Cartan
subalgebra of `𝔤_ℂ` is split and, for every split Cartan subalgebra `𝔥` and real-regular
`Y ∈ 𝔥`, each central character of `Z(𝔤_ℂ)` is the character of only finitely many mirror
Verma right ideals, then for a finitely generated `(𝔤_ℂ, K)`-module `X` with `X / 𝔫 X`
finite dimensional on which `Z(𝔤_ℂ)` acts locally finitely, the `𝔤_ℂ`-stable subspaces of
the Jacquet module satisfy both chain conditions. The Cartan subalgebra is one through `H₀`
(`exists_isCartanSubalgebra_mem`) and `Y` is dominant for `H₀`
(`exists_isRealRegular_dominant`). -/
theorem wellFounded_jacquetSubmodules_of_cartan [FiniteDimensional ℂ R.complexLieAlgebra]
    (P : ParabolicPair R) (X : GKModule.{u, v, w} R)
    [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]
    (hfg : X.IsFinitelyGenerated)
    (hZ : ∀ x : X.Space, IsEnvelopingCenterFinite R X.lieAction x)
    (hsplit : ∀ H : LieSubalgebra ℂ R.complexLieAlgebra, H.IsCartanSubalgebra →
      IsSplitCartan H)
    (hfin : ∀ H : LieSubalgebra ℂ R.complexLieAlgebra, IsSplitCartan H → ∀ Y : H,
      IsRealRegular H Y → ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        {lam : H →ₗ[ℂ] ℂ | ∀ z : R.envelopingCenter,
          (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) -
            algebraMap ℂ _ (χ z) ∈ vermaIdeal H Y lam}.Finite) :
    WellFoundedLT (X.JacquetSubmodules P) ∧ WellFoundedGT (X.JacquetSubmodules P) := by
  obtain ⟨H, hHC, hmem⟩ := exists_isCartanSubalgebra_mem (K := ℂ) P.regularComplex
    P.regularComplex_lie_eq_zero_of_lie_lie
  have hC := hsplit H hHC
  let H₀ : H := ⟨P.regularComplex, hmem⟩
  obtain ⟨Y, hY, hdom⟩ := exists_isRealRegular_dominant hC H₀
  refine wellFounded_jacquetSubmodules_of_splitCartan P X hfg hZ hC H₀ rfl hY ?_ ?_
    (hfin H hC Y hY)
  · intro h y hy
    refine P.lie_mem_complexNilradical_of_lie_eq_smul (c := 0) ?_ le_rfl hy
    have := hC.isLieAbelian
    have h1 : ⁅H₀, h⁆ = 0 := trivial_lie_zero H H H₀ h
    have h2 := congrArg (fun z : H => (z : R.complexLieAlgebra)) h1
    rw [zero_smul]
    exact h2
  · intro E hE y hy
    refine Submodule.iSup_induction _ (motive := fun E => ⁅E, y⁆ ∈ P.complexNilradical) hE
      ?_ ?_ ?_
    · intro χ E hE
      refine Submodule.iSup_induction _ (motive := fun E => ⁅E, y⁆ ∈ P.complexNilradical) hE
        ?_ ?_ ?_
      · intro hχ E hE
        by_cases hE0 : E = 0
        · rw [hE0, complexLieAlgebra_zero_lie]
          exact zero_mem _
        have hne : weightSpace R.complexLieAlgebra χ ≠ ⊥ := fun hbot =>
          hE0 ((LieSubmodule.eq_bot_iff (N := weightSpace R.complexLieAlgebra χ)).mp hbot E hE)
        exact P.lie_mem_complexNilradical_of_lie_eq_smul
          ((mem_weightSpace _ _).mp hE H₀) (hdom χ hne hχ) hy
      · rw [complexLieAlgebra_zero_lie]
        exact zero_mem _
      · intro a b ha hb
        rw [complexLieAlgebra_add_lie]
        exact add_mem ha hb
    · rw [complexLieAlgebra_zero_lie]
      exact zero_mem _
    · intro a b ha hb
      rw [complexLieAlgebra_add_lie]
      exact add_mem ha hb

end GKModule

end Langlands.RealReductive
