import Langlands.Representation.RealReductive.JacquetModuleLieStable

/-! # Generalized eigenspaces of `H₀` on the Jacquet module

For a `(𝔤_ℂ, K)`-module `X` with `X / 𝔫X` finite dimensional, the quotients `X / 𝔫^k X` are
finite dimensional, and a linear form in the Jacquet module that is a generalized eigenvector
of the transpose of `π(H₀)` for a fixed eigenvalue vanishes on `𝔫^{k₀} X` for a `k₀` that
depends only on the eigenvalue. So the generalized eigenspaces of the transpose of `π(H₀)` on
the Jacquet module are finite dimensional (Wallach 1988, proof of Lemma 4.1.4, printed
pp. 110–111, for the weights of `𝔞`). -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Polynomial

universe u v w

section Polynomials

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- If `A ∘ f = f ∘ B`, then `p(A) ∘ f = f ∘ p(B)` for every polynomial `p`. -/
theorem aeval_apply_of_intertwine {A : Module.End ℂ W} {B : Module.End ℂ V} {f : V →ₗ[ℂ] W}
    (hAB : ∀ x, A (f x) = f (B x)) (p : ℂ[X]) : ∀ x, aeval A p (f x) = f (aeval B p x) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro x
    rw [aeval_C, aeval_C, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | add p q hp hq =>
    intro x
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq, map_add]
  | monomial n a hn =>
    intro x
    rw [pow_succ, ← mul_assoc, map_mul (aeval A) (C a * X ^ n) X,
      map_mul (aeval B) (C a * X ^ n) X, aeval_X, aeval_X, Module.End.mul_apply,
      Module.End.mul_apply, hAB, hn]

/-- A polynomial in `h` preserves every `h`-stable subspace. -/
theorem aeval_mem_of_stable (h : Module.End ℂ V) {N : Submodule ℂ V} (hN : ∀ x ∈ N, h x ∈ N)
    (p : ℂ[X]) : ∀ x ∈ N, aeval h p x ∈ N := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro x hx
    rw [aeval_C, Module.algebraMap_end_apply]
    exact N.smul_mem a hx
  | add p q hp hq =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact add_mem (hp x hx) (hq x hx)
  | monomial n a hn =>
    intro x hx
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]
    exact hn _ (hN x hx)

/-- **Vanishing by coprimality.** Let `N' ⊆ V` be `h`-stable, `q(h) N ⊆ N'` with `q(c) ≠ 0`,
and `l` a linear form vanishing on `N'` and killed by `(h - c)^m` on the right. Then `l`
vanishes on `N`. -/
theorem dual_vanish_of_coprime (h : Module.End ℂ V) {N N' : Submodule ℂ V}
    (hN' : ∀ x ∈ N', h x ∈ N') (q : ℂ[X]) (hq : ∀ x ∈ N, aeval h q x ∈ N') (c : ℂ)
    (hc : q.eval c ≠ 0) (m : ℕ) (l : Module.Dual ℂ V) (hl : ∀ x ∈ N', l x = 0)
    (hlm : ∀ x, l (aeval h ((X - C c) ^ m) x) = 0) : ∀ x ∈ N, l x = 0 := by
  have hcop : IsCoprime q ((X - C c) ^ m) := by
    refine IsCoprime.pow_right ?_
    refine ((Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd.mpr ?_).symm
    rw [Polynomial.dvd_iff_isRoot]
    exact hc
  obtain ⟨a, b, hab⟩ := hcop
  intro x hx
  have hcomm : ∀ y, aeval h b (aeval h ((X - C c) ^ m) y) =
      aeval h ((X - C c) ^ m) (aeval h b y) := fun y => by
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  have hx' : x = aeval h a (aeval h q x) + aeval h ((X - C c) ^ m) (aeval h b x) := by
    have h1 := congrArg (fun p => aeval h p x) hab
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.one_apply] at h1
    rw [← hcomm, h1]
  rw [hx', map_add, hl _ (aeval_mem_of_stable h hN' a _ (hq x hx)), hlm, add_zero]

end Polynomials

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

/-- The regular element `H₀ = 1 ⊗ H₀` of `𝔤_ℂ`. -/
def regularComplex (P : ParabolicPair R) : R.complexLieAlgebra :=
  (1 : ℂ) ⊗ₜ[ℝ] P.regularLie

theorem mem_iwasawa_of_mem_nilradical (P : ParabolicPair R) {y : R.lieAlgebra}
    (hy : (y : 𝔸) ∈ P.nilradical) :
    y ∈ ⨆ μ : {μ : ℝ // 0 < μ}, (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ.val := by
  have h : y ∈ P.nilradical.comap R.lieAlgebra.toSubmodule.subtype := hy
  rw [P.nilradical_comap_eq_iwasawaNilpotentSpace] at h
  exact h

theorem mem_nilradical_of_mem_iwasawa (P : ParabolicPair R) {y : R.lieAlgebra}
    (hy : y ∈ ⨆ μ : {μ : ℝ // 0 < μ},
      (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ.val) :
    (y : 𝔸) ∈ P.nilradical := by
  have h : y ∈ P.nilradical.comap R.lieAlgebra.toSubmodule.subtype := by
    rw [P.nilradical_comap_eq_iwasawaNilpotentSpace]
    exact hy
  exact h

theorem lie_regularLie_mem_nilradical (P : ParabolicPair R) {y : R.lieAlgebra}
    (hy : (y : 𝔸) ∈ P.nilradical) :
    ((⁅P.regularLie, y⁆ : R.lieAlgebra) : 𝔸) ∈ P.nilradical := by
  apply mem_nilradical_of_mem_iwasawa
  refine Submodule.iSup_induction _
    (motive := fun y => ⁅P.regularLie, y⁆ ∈ ⨆ μ : {μ : ℝ // 0 < μ},
      (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ.val)
    (mem_iwasawa_of_mem_nilradical P hy) ?_ ?_ ?_
  · intro μ z hz
    have hz' := hz
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hz'
    rw [hz']
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem μ hz)
  · rw [lie_zero]
    exact zero_mem _
  · intro a b ha hb
    rw [lie_add]
    exact add_mem ha hb

/-- `ad H₀` preserves `𝔫_ℂ`. -/
theorem lie_regularComplex_mem_complexNilradical (P : ParabolicPair R)
    {y : R.complexLieAlgebra} (hy : y ∈ P.complexNilradical) :
    ⁅P.regularComplex, y⁆ ∈ P.complexNilradical := by
  obtain ⟨a, rfl⟩ := hy
  induction a using TensorProduct.inductionOn with
  | tmul c y' =>
    rw [LinearMap.baseChange_tmul, regularComplex, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul]
    exact Submodule.tmul_mem_baseChange_of_mem _ (P.lie_regularLie_mem_nilradical y'.2)
  | add a₁ a₂ h₁ h₂ =>
    rw [map_add]
    convert add_mem h₁ h₂ using 1
    exact lie_add (L := R.complexLieAlgebra) (M := R.complexLieAlgebra) _ _ _

end ParabolicPair

namespace GKModule

/-- An element of `𝔤_ℂ` normalizing `𝔫_ℂ` preserves every `𝔫^k X`. -/
theorem lieAction_mem_nilradicalPower_of_normalizes (P : ParabolicPair R)
    (X : GKModule.{u, v, w} R) {Y : R.complexLieAlgebra}
    (hY : ∀ y ∈ P.complexNilradical, ⁅Y, y⁆ ∈ P.complexNilradical) :
    ∀ k : ℕ, ∀ x ∈ X.nilradicalPower P k, X.lieAction Y x ∈ X.nilradicalPower P k
  | 0 => fun _ _ => Submodule.mem_top
  | k + 1 => by
    intro x hx
    rw [nilradicalPower_succ] at hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨y, hy, z, hz, rfl⟩ := hv
      have hcomm : X.lieAction ⁅Y, y⁆ z =
          X.lieAction Y (X.lieAction y z) - X.lieAction y (X.lieAction Y z) := by
        rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
          Module.End.mul_apply]
      rw [show X.lieAction Y (X.lieAction y z) =
          X.lieAction y (X.lieAction Y z) + X.lieAction ⁅Y, y⁆ z by rw [hcomm]; abel]
      exact add_mem (lieAction_mem_nilradicalPower_succ P X hy
          (lieAction_mem_nilradicalPower_of_normalizes P X hY k z hz))
        (lieAction_mem_nilradicalPower_succ P X (hY y hy) hz)
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- `π(H₀)` preserves every `𝔫^k X`. -/
theorem regular_mem_nilradicalPower (P : ParabolicPair R) (X : GKModule.{u, v, w} R)
    (k : ℕ) : ∀ x ∈ X.nilradicalPower P k,
      X.lieAction P.regularComplex x ∈ X.nilradicalPower P k :=
  lieAction_mem_nilradicalPower_of_normalizes P X
    (fun _ hy => P.lie_regularComplex_mem_complexNilradical hy) k

/-- For `y` in the eigenspace of `ad H₀` for `μ`, `π(H₀) π(c ⊗ y) = π(c ⊗ y) (π(H₀) + μ)`. -/
theorem regular_lieAction_tmul (P : ParabolicPair R) (X : GKModule.{u, v, w} R) (c : ℂ)
    {y : R.lieAlgebra} {μ : ℝ}
    (hy : y ∈ (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ) (x : X.Space) :
    X.lieAction P.regularComplex (X.lieAction (c ⊗ₜ[ℝ] y) x) =
      X.lieAction (c ⊗ₜ[ℝ] y)
        ((X.lieAction P.regularComplex + algebraMap ℂ (Module.End ℂ X.Space) (μ : ℂ)) x) := by
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hy
  have hb : ⁅P.regularComplex, c ⊗ₜ[ℝ] y⁆ =
      (μ : ℂ) • (c ⊗ₜ[ℝ] y : R.complexLieAlgebra) := by
    rw [ParabolicPair.regularComplex, LieAlgebra.ExtendScalars.bracket_tmul, hy, one_mul,
      TensorProduct.tmul_smul, Complex.coe_smul]
    rfl
  have hcomm : X.lieAction ⁅P.regularComplex, c ⊗ₜ[ℝ] y⁆ x =
      X.lieAction P.regularComplex (X.lieAction (c ⊗ₜ[ℝ] y) x) -
        X.lieAction (c ⊗ₜ[ℝ] y) (X.lieAction P.regularComplex x) := by
    rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply]
  rw [hb, map_smul, LinearMap.smul_apply] at hcomm
  rw [LinearMap.add_apply, Module.algebraMap_end_apply, map_add, map_smul, hcomm]
  abel

/-- **`X / 𝔫^k X` is finite dimensional** when `X / 𝔫 X` is. -/
theorem finiteDimensional_quotient_nilradicalPower (P : ParabolicPair R)
    (X : GKModule.{u, v, w} R) [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]
    (k : ℕ) : FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P k) := by
  have : FiniteDimensional ℂ P.complexNilradical := by
    show FiniteDimensional ℂ P.complexNilradical.toSubmodule
    infer_instance
  let b := Module.finBasis ℂ P.complexNilradical
  have hlayer : ∀ j : ℕ, ∃ D : Submodule ℂ X.Space, FiniteDimensional ℂ D ∧
      X.nilradicalPower P j ≤ D ⊔ X.nilradicalPower P (j + 1) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨F, hF⟩ := Submodule.exists_isCompl (X.nilradicalPower P 1)
      have : FiniteDimensional ℂ F :=
        LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl _ F hF)
      refine ⟨F, this, ?_⟩
      rw [hF.symm.sup_eq_top]
      exact le_top
    | succ j ih =>
      obtain ⟨D, hD, hle⟩ := ih
      refine ⟨⨆ i, D.map (X.lieAction (b i : R.complexLieAlgebra)), inferInstance, ?_⟩
      intro x hx
      rw [nilradicalPower_succ] at hx
      induction hx using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨y, hy, z, hz, rfl⟩ := hv
        obtain ⟨d, hd, z', hz', rfl⟩ := Submodule.mem_sup.mp (hle hz)
        rw [map_add]
        refine add_mem (Submodule.mem_sup_left ?_)
          (Submodule.mem_sup_right (lieAction_mem_nilradicalPower_succ P X hy hz'))
        have hy' : y = ∑ i, b.repr ⟨y, hy⟩ i • ((b i : P.complexNilradical) :
            R.complexLieAlgebra) := by
          calc y = ((⟨y, hy⟩ : P.complexNilradical) : R.complexLieAlgebra) := rfl
            _ = ((∑ i, b.repr ⟨y, hy⟩ i • b i : P.complexNilradical) :
                R.complexLieAlgebra) := by rw [b.sum_repr]
            _ = _ := by rw [AddSubmonoidClass.coe_finsetSum]; rfl
        rw [hy', map_sum, LinearMap.sum_apply]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i
          (Submodule.mem_map_of_mem hd))
      | zero => exact zero_mem _
      | add a c _ _ ha hc => exact add_mem ha hc
      | smul c a _ ha => exact Submodule.smul_mem _ c ha
  have htop : ∀ k : ℕ, ∃ E : Submodule ℂ X.Space, FiniteDimensional ℂ E ∧
      E ⊔ X.nilradicalPower P k = ⊤ := by
    intro k
    induction k with
    | zero => exact ⟨⊥, inferInstance, by rw [bot_sup_eq]; rfl⟩
    | succ k ih =>
      obtain ⟨E, hE, hEk⟩ := ih
      obtain ⟨D, hD, hle⟩ := hlayer k
      refine ⟨E ⊔ D, inferInstance, eq_top_iff.mpr ?_⟩
      rw [← hEk, sup_assoc]
      exact sup_le_sup_left hle E
  obtain ⟨E, hE, hEk⟩ := htop k
  have hsurj : Function.Surjective ((X.nilradicalPower P k).mkQ ∘ₗ E.subtype) := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    have hx : x ∈ E ⊔ X.nilradicalPower P k := by rw [hEk]; exact Submodule.mem_top
    obtain ⟨e, he, n, hn, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨e, he⟩, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hn, add_zero]
  exact Module.Finite.of_surjective _ hsurj

/-- The forms vanishing on `𝔫^k X` form a finite-dimensional space. -/
theorem finiteDimensional_dualAnnihilator_nilradicalPower (P : ParabolicPair R)
    (X : GKModule.{u, v, w} R) [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]
    (k : ℕ) : FiniteDimensional ℂ (X.nilradicalPower P k).dualAnnihilator := by
  have := finiteDimensional_quotient_nilradicalPower P X k
  exact LinearEquiv.finiteDimensional (Submodule.dualQuotEquivDualAnnihilator _)

/-- **Layer polynomials.** There are `δ > 0` and `r₀` such that for every `j` some polynomial
`q` maps `𝔫^j X` into `𝔫^{j+1} X` under `π(H₀)` and has no root of real part `< j δ + r₀`:
`q₀` is the characteristic polynomial of `π(H₀)` on `X / 𝔫 X`, and
`q_{j+1}(t) = ∏_μ q_j(t - μ)` over the positive eigenvalues `μ` of `ad H₀`, `δ` being the
smallest of them. -/
theorem exists_layer_polynomial (P : ParabolicPair R) (X : GKModule.{u, v, w} R)
    [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)] :
    ∃ δ r₀ : ℝ, 0 < δ ∧ ∀ j : ℕ, ∃ q : ℂ[X],
      (∀ x ∈ X.nilradicalPower P j,
        aeval (X.lieAction P.regularComplex) q x ∈ X.nilradicalPower P (j + 1)) ∧
      ∀ c : ℂ, c.re < (j : ℝ) * δ + r₀ → q.eval c ≠ 0 := by
  set h := X.lieAction P.regularComplex with hh
  set f := LieAlgebra.ad ℝ R.lieAlgebra P.regularLie with hf
  have hfin := Module.End.finite_hasEigenvalue f
  let M : Finset ℝ := hfin.toFinset.filter (0 < ·)
  have hM : ∀ μ : ℝ, 0 < μ → f.eigenspace μ ≠ ⊥ → μ ∈ M := fun μ hμ hE => by
    simp only [M, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨Module.End.hasEigenvalue_iff.mpr hE, hμ⟩
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ M, δ ≤ μ := by
    rcases M.eq_empty_or_nonempty with hMe | hMn
    · exact ⟨1, one_pos, fun μ hμ => by rw [hMe] at hμ; exact absurd hμ (Finset.notMem_empty μ)⟩
    · refine ⟨M.min' hMn, ?_, fun μ hμ => M.min'_le μ hμ⟩
      have := M.min'_mem hMn
      simp only [M, Finset.mem_filter] at this
      exact this.2
  -- the base polynomial
  set N₁ := X.nilradicalPower P 1 with hN₁
  have hN₁h : N₁ ≤ N₁.comap h := fun x hx => regular_mem_nilradicalPower P X 1 x hx
  let hbar : Module.End ℂ (X.Space ⧸ N₁) := N₁.mapQ N₁ h hN₁h
  let q₀ : ℂ[X] := hbar.charpoly
  have hq₀ne : q₀ ≠ 0 := (LinearMap.charpoly_monic hbar).ne_zero
  obtain ⟨r₀, hr₀⟩ := (q₀.roots.toFinset.image Complex.re).bddBelow
  refine ⟨δ, r₀, hδ, fun j => ?_⟩
  induction j with
  | zero =>
    refine ⟨q₀, fun x _ => ?_, fun c hc hq => ?_⟩
    · have hcomm : ∀ y, hbar (N₁.mkQ y) = N₁.mkQ (h y) := fun y => rfl
      have h1 := aeval_apply_of_intertwine hcomm q₀ x
      rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, eq_comm,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    · have hmem : c.re ∈ (q₀.roots.toFinset.image Complex.re : Set ℝ) := by
        rw [Finset.coe_image]
        refine ⟨c, ?_, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq₀ne]
        exact hq
      have := hr₀ hmem
      push_cast at hc
      linarith
  | succ j ih =>
    obtain ⟨q, hq1, hq2⟩ := ih
    refine ⟨∏ μ ∈ M, q.comp (Polynomial.X - C (μ : ℂ)), ?_, fun c hc => ?_⟩
    · intro x hx
      rw [nilradicalPower_succ] at hx
      induction hx using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨y, hy, z, hz, rfl⟩ := hv
        obtain ⟨a, rfl⟩ := hy
        induction a using TensorProduct.inductionOn with
        | add a₁ a₂ h₁ h₂ =>
          rw [map_add, map_add, LinearMap.add_apply, map_add]
          exact add_mem h₁ h₂
        | tmul c y' =>
          rw [LinearMap.baseChange_tmul]
          have hy'' := P.mem_iwasawa_of_mem_nilradical y'.2
          refine Submodule.iSup_induction _
            (motive := fun t => aeval h (∏ μ ∈ M, q.comp (Polynomial.X - C (μ : ℂ)))
              (X.lieAction (c ⊗ₜ[ℝ] t) z) ∈ X.nilradicalPower P (j + 1 + 1)) hy'' ?_ ?_ ?_
          · intro μ t ht
            by_cases ht0 : t = 0
            · rw [ht0, TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply, map_zero]
              exact zero_mem _
            have hμM : μ.val ∈ M :=
              hM μ.val μ.2 ((Submodule.ne_bot_iff _).mpr ⟨t, ht, ht0⟩)
            have hct : (c ⊗ₜ[ℝ] t : R.complexLieAlgebra) ∈ P.complexNilradical :=
              Submodule.tmul_mem_baseChange_of_mem _
                (P.mem_nilradical_of_mem_iwasawa (Submodule.mem_iSup_of_mem μ ht))
            set B := h + algebraMap ℂ (Module.End ℂ X.Space) (μ.val : ℂ) with hB
            rw [aeval_apply_of_intertwine (A := h) (B := B)
              (fun x => regular_lieAction_tmul P X c ht x)]
            refine lieAction_mem_nilradicalPower_succ P X hct ?_
            rw [← Finset.prod_erase_mul _ _ hμM, map_mul, Module.End.mul_apply]
            have hBstab : ∀ x ∈ X.nilradicalPower P (j + 1), B x ∈ X.nilradicalPower P (j + 1) :=
              fun x hx => by
                rw [hB, LinearMap.add_apply, Module.algebraMap_end_apply]
                exact add_mem (regular_mem_nilradicalPower P X (j + 1) x hx)
                  (Submodule.smul_mem _ _ hx)
            refine aeval_mem_of_stable B hBstab _ _ ?_
            have hBX : aeval B (Polynomial.X - C (μ.val : ℂ)) = h := by
              rw [map_sub, aeval_X, aeval_C, hB, add_sub_cancel_right]
            rw [Polynomial.aeval_comp, hBX]
            exact hq1 z hz
          · rw [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply, map_zero]
            exact zero_mem _
          · intro t₁ t₂ h₁ h₂
            rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply, map_add]
            exact add_mem h₁ h₂
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb
    · rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun μ hμ => ?_
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine hq2 _ ?_
      have h1 := hδle μ hμ
      rw [Complex.sub_re, Complex.ofReal_re]
      push_cast at hc
      linarith

/-- **Generalized eigenvectors in the Jacquet module vanish on a fixed `𝔫^{k₀} X`.** For each
`c ∈ ℂ` there is `k₀` such that every `λ` in the Jacquet module with `λ ∘ (π(H₀) - c)^m = 0`
for some `m` vanishes on `𝔫^{k₀} X` (Wallach 1988, proof of Lemma 4.1.4, printed p. 111). -/
theorem exists_nilradicalPower_of_genEigen (P : ParabolicPair R) (X : GKModule.{u, v, w} R)
    [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)] (c : ℂ) :
    ∃ k₀ : ℕ, ∀ l ∈ X.jacquetModule P, ∀ m : ℕ,
      (∀ x, l (aeval (X.lieAction P.regularComplex) ((Polynomial.X - C c) ^ m) x) = 0) →
      ∀ x ∈ X.nilradicalPower P k₀, l x = 0 := by
  obtain ⟨δ, r₀, hδ, hq⟩ := exists_layer_polynomial P X
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((c.re - r₀) / δ)
  have hk₀' : c.re < (k₀ : ℝ) * δ + r₀ := by
    have := (div_lt_iff₀ hδ).mp hk₀
    linarith
  refine ⟨k₀, fun l hl m hlm => ?_⟩
  obtain ⟨k, hk⟩ := (mem_jacquetModule_iff P X l).mp hl
  have hstep : ∀ i : ℕ, (∀ x ∈ X.nilradicalPower P (k₀ + i + 1), l x = 0) →
      ∀ x ∈ X.nilradicalPower P (k₀ + i), l x = 0 := by
    intro i hi
    obtain ⟨q, hq1, hq2⟩ := hq (k₀ + i)
    refine dual_vanish_of_coprime _ (regular_mem_nilradicalPower P X (k₀ + i + 1)) q hq1 c
      (hq2 c ?_) m l hi hlm
    have : (k₀ : ℝ) * δ ≤ ((k₀ + i : ℕ) : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right k₀ i) hδ.le
    linarith
  have hdown : ∀ d : ℕ, (∀ x ∈ X.nilradicalPower P (k₀ + d), l x = 0) →
      ∀ x ∈ X.nilradicalPower P k₀, l x = 0 := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih => exact fun hd => ih (hstep d hd)
  exact hdown k fun x hx => hk x (nilradicalPower_antitone P X (Nat.le_add_left k k₀) hx)

/-- **Generalized eigenspaces are finite dimensional.** A subspace of the Jacquet module made
of generalized eigenvectors of the transpose of `π(H₀)` for one eigenvalue `c` is finite
dimensional: it lies in the forms vanishing on `𝔫^{k₀} X`. -/
theorem finiteDimensional_of_genEigen (P : ParabolicPair R) (X : GKModule.{u, v, w} R)
    [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)] (c : ℂ)
    (W : Submodule ℂ (Module.Dual ℂ X.Space)) (hWJ : W ≤ X.jacquetModule P)
    (hW : ∀ l ∈ W, ∃ m : ℕ,
      ∀ x, l (aeval (X.lieAction P.regularComplex) ((Polynomial.X - C c) ^ m) x) = 0) :
    FiniteDimensional ℂ W := by
  obtain ⟨k₀, hk₀⟩ := exists_nilradicalPower_of_genEigen P X c
  have hle : W ≤ (X.nilradicalPower P k₀).dualAnnihilator := fun l hl => by
    obtain ⟨m, hm⟩ := hW l hl
    rw [Submodule.mem_dualAnnihilator]
    exact hk₀ l (hWJ hl) m hm
  have := finiteDimensional_dualAnnihilator_nilradicalPower P X k₀
  exact Submodule.finiteDimensional_of_le hle

end GKModule

end Langlands.RealReductive
