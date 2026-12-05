import Langlands.Shimura.Satake.ChartDominance

/-! # Cartan decomposition with dominant representatives for an unramified chart

For an unramified chart `c` at a place `p` unramified in `K`, every point `g` of `G(ℚ_p)` lies in
a double coset `K_p λ(p) K_p` of the level for a dominant cocharacter `λ` (`exists_cartan`).

The diagonalization by two points of the level (`exists_diagonal_in_double_coset`) repeats the
argument of the Library's proof of the commutativity of the Hecke algebra of the chart level
(`Langlands.Shimura.Unitary.UnramifiedChartHeckeProof`, where it is private). The diagonal point
is `λ(p)` times a point of `T ∩ K_p`, and a Weyl point of the level conjugates `λ(p)` to
`(w • λ)(p)` with `w • λ` dominant.
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped NumberField TensorProduct Valued WithZero

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "Places" => FinitePlacesAbove K p
local notation "ChartMatrices" => MatrixProduct K p n
local notation "conjPlace" => placeConj (E := E) p

variable (c : UnramifiedChart σ p n)

local notation "θ" => transportedInvolution σ c.charts
local notation "coords" => fun g : LocalPoints σ p => (pointUnit c.charts g : ChartMatrices)

section Diagonal

/-- Being diagonal at one place forces diagonality at its conjugate. -/
theorem diagonal_at_conj (g : LocalPoints σ p) (q : Places)
    (hd : (coords g q).IsDiag) : (coords g (conjPlace q)).IsDiag := by
  let z := conjPlace q
  have hD : (θ (coords g) z).IsDiag := by
    intro i j hij
    rw [c.involution_eq]
    have he : conjPlace z = q := placeConj_placeConj _ _
    have hd' : (coords g (conjPlace z)).IsDiag := he ▸ hd
    rw [hd' (Fin.rev_injective.ne hij.symm), map_zero]
  have hprod := congrFun (pointUnit_similitude c.charts g) z
  simp only [Pi.mul_apply, chartEquiv_algebraMap, Matrix.algebraMap_eq_diagonal] at hprod
  rw [← hD.diagonal_diag] at hprod
  have hz (i j : Fin n) := congrArg (fun M : PlaceMatrix n z => M i j) hprod
  have hne (j : Fin n) : (θ (coords g) z).diag j ≠ 0 := by
    have he := hz j j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq] at he
    change coords g z j j * (θ (coords g) z).diag j =
      FiniteExtension.completionMap p z.1 (g.1.2 : p.adicCompletion ℚ) at he
    have h : coords g z j j * (θ (coords g) z).diag j ≠ 0 := by
      rw [he]
      exact (map_ne_zero _).mpr g.1.2.ne_zero
    exact right_ne_zero_of_mul h
  intro i j hij
  have he := hz i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hij] at he
  exact (mul_eq_zero.mp he).resolve_right (hne j)

/-- Diagonalize at a fixed place by integral isometries supported there. -/
theorem reduce_fixed_place (hn : n ≠ 0) (g : LocalPoints σ p) (q : Places)
    (hq : conjPlace q = q) :
    ∃ a ∈ c.level, ∃ b ∈ c.level, (coords (a * g * b) q).IsDiag ∧
      ∀ z, z ≠ q → coords a z = 1 ∧ coords b z = 1 := by
  let d := transferHom hq (c.conj q)
  let vq : Valuation (q.1.adicCompletion K) ℤᵐ⁰ := Valued.v
  have hθ (X : ChartMatrices) (i j : Fin n) :
      θ X q i j = d (X q (Fin.rev j) (Fin.rev i)) :=
    (c.involution_eq X q i j).trans (transferHom_apply hq (c.conj q) X _ _).symm
  have hd (x : q.1.adicCompletion K) : d (d x) = x := by
    let X : ChartMatrices := matrixAt q (Matrix.of fun _ _ => x)
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have he := congrArg (fun M : ChartMatrices => M q i i) (chart_involution_involutive c X)
    rw [hθ, hθ, Fin.rev_rev] at he
    simpa only [X, matrixAt_self, Matrix.of_apply] using he
  have hvi : ∀ x, vq x ≤ 1 → vq (d x) ≤ 1 :=
    transferHom_integral hq (c.conj q) (c.conj_integer q)
  let μ := FiniteExtension.completionMap p q.1 (g.1.2 : p.adicCompletion ℚ)
  have hμ : μ ≠ 0 := (map_ne_zero _).mpr g.1.2.ne_zero
  have hsim : coords g q * AntidiagonalCartan.adjoint Fin.revPerm d (coords g q) = μ • 1 := by
    have h := congrFun (pointUnit_similitude c.charts g) q
    rw [Pi.mul_apply, chartEquiv_algebraMap, Algebra.algebraMap_eq_smul_one] at h
    have he : θ (coords g) q = AntidiagonalCartan.adjoint Fin.revPerm d (coords g q) :=
      Matrix.ext fun i j => hθ (coords g) i j
    rw [← he]
    exact h
  obtain ⟨U, V, hU, hV, hdiag⟩ :=
    AntidiagonalCartan.antidiagonalCartan (v := vq) (r := Fin.revPerm) (c := d)
      Fin.rev_rev rev_fixed_unique hd hvi (coords g q) μ hμ hsim
  have lift (W : PlaceMatrix n q) (hW : AntidiagonalCartan.IntegralIsometry vq Fin.revPerm d W) :
      ∃ k ∈ c.level, coords k = matrixAt q W := by
    refine exists_level_of_integral_isometry c (matrixAt_integral q hW.1) ?_
    funext z
    by_cases hz : z = q
    · subst z
      have he : θ (matrixAt q W) q = AntidiagonalCartan.adjoint Fin.revPerm d W := by
        apply Matrix.ext
        intro i j
        rw [hθ, matrixAt_self]
        rfl
      rw [Pi.mul_apply, matrixAt_self, he, Pi.one_apply]
      exact hW.2
    · rw [Pi.mul_apply, matrixAt_other hz,
        involution_at_eq_one c (matrixAt_other (conjPlace_ne_of_ne (by rwa [hq])) W),
        one_mul, Pi.one_apply]
  obtain ⟨a, ha, hUa⟩ := lift U hU
  obtain ⟨b, hb, hVb⟩ := lift V hV
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · simp only [map_mul, Units.val_mul, Pi.mul_apply]
    simpa only [hUa, hVb, matrixAt_self] using hdiag
  · intro z hz
    rw [hUa, hVb, matrixAt_other hz, matrixAt_other hz]
    exact ⟨rfl, rfl⟩

theorem primeUnit_uniformizing (q : Places)
    (hq : q.1.asIdeal.ramificationIdx (𝓞 ℚ) = 1) :
    GeneralLinear.Iwasawa.IsUniformizingElement
      (Valued.v : Valuation (q.1.adicCompletion K) ℤᵐ⁰) (primeUnit p q) := by
  have hv : Valued.v ((primeUnit p q : (q.1.adicCompletion K)ˣ) : q.1.adicCompletion K) =
      WithZero.exp (-1 : ℤ) := valued_residuePrime_place q hq
  refine ⟨?_, fun y hy => ?_⟩
  · rw [hv, WithZero.exp_lt_one_iff]
    decide
  · obtain ⟨z, hz, _⟩ := exists_valued_eq q hq hy
    refine ⟨z, ?_⟩
    rw [hz, hv, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one]

/-- Apply the general linear Cartan decomposition at a split place. -/
theorem reduce_split_place (hp : IsUnramifiedAt p K) (g : LocalPoints σ p) (q : Places)
    (hq : conjPlace q ≠ q) :
    ∃ a ∈ c.level, ∃ b ∈ c.level, (coords (a * g * b) q).IsDiag ∧
      ∀ z, z ≠ q → z ≠ conjPlace q → coords a z = 1 ∧ coords b z = 1 := by
  let U := pointUnit c.charts g
  let X : Matrix.GeneralLinearGroup (Fin n) (q.1.adicCompletion K) :=
    ⟨U.val q, U.inv q, congrFun U.val_inv q, congrFun U.inv_val q⟩
  let vq : Valuation (q.1.adicCompletion K) ℤᵐ⁰ := Valued.v
  have hπ : GeneralLinear.Iwasawa.IsUniformizingElement vq (primeUnit p q) :=
    primeUnit_uniformizing q (hp q)
  obtain ⟨lam, -, k₁, hk₁, k₂, hk₂, hX⟩ := GeneralLinear.Cartan.exists_cartan hπ n X
  have lift (k : Matrix.GeneralLinearGroup (Fin n) (q.1.adicCompletion K))
      (hk : k ∈ GeneralLinear.Iwasawa.integralRange vq n) :=
    lift_split_level c q hq k (GeneralLinear.Cartan.entry_mem_of_mem hk)
      (GeneralLinear.Cartan.entry_mem_of_mem (inv_mem hk))
  obtain ⟨a, ha, haq, harest⟩ := lift k₁⁻¹ (inv_mem hk₁)
  obtain ⟨b, hb, hbq, hbrest⟩ := lift k₂⁻¹ (inv_mem hk₂)
  refine ⟨a, ha, b, hb, ?_, fun z hz hzc => ⟨harest z hz hzc, hbrest z hz hzc⟩⟩
  have he : k₁⁻¹ * X * k₂⁻¹ = GeneralLinear.Iwasawa.torus (primeUnit p q) lam := by
    rw [hX]
    group
  have hm := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) (q.1.adicCompletion K) => M.val) he
  simp only [Units.val_mul, GeneralLinear.Iwasawa.torus_val] at hm
  simp only [map_mul, Units.val_mul, Pi.mul_apply, haq, hbq]
  change ((k₁⁻¹).val * X.val * (k₂⁻¹).val).IsDiag
  rw [hm]
  exact Matrix.isDiag_diagonal _

/-- Diagonalize over all conjugation orbits, with two factors in the chart level. -/
theorem exists_diagonal_in_double_coset (hp : IsUnramifiedAt p K) (g : LocalPoints σ p) :
    ∃ a ∈ c.level, ∃ b ∈ c.level, ∀ q, (coords (a * g * b) q).IsDiag := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨1, one_mem _, 1, one_mem _, fun _ i => i.elim0⟩
  suffices reduce : ∀ s : Finset Places, (∀ q, conjPlace q ∈ s ↔ q ∈ s) →
      ∀ g : LocalPoints σ p, (∀ q ∉ s, (coords g q).IsDiag) →
        ∃ a ∈ c.level, ∃ b ∈ c.level, ∀ q, (coords (a * g * b) q).IsDiag by
    exact reduce Finset.univ (fun _ => by simp) g (fun q h => (h (Finset.mem_univ q)).elim)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs g hg
    rcases s.eq_empty_or_nonempty with rfl | ⟨q, hqs⟩
    · refine ⟨1, one_mem _, 1, one_mem _, fun q => ?_⟩
      simpa only [one_mul, mul_one] using hg q (Finset.notMem_empty q)
    have hstep : ∃ a ∈ c.level, ∃ b ∈ c.level, (coords (a * g * b) q).IsDiag ∧
        ∀ z, z ≠ q → z ≠ conjPlace q → coords a z = 1 ∧ coords b z = 1 := by
      by_cases hq : conjPlace q = q
      · obtain ⟨a, ha, b, hb, hdiag, hrest⟩ := reduce_fixed_place c hn g q hq
        exact ⟨a, ha, b, hb, hdiag, fun z hz _ => hrest z hz⟩
      · exact reduce_split_place c hp g q hq
    obtain ⟨a, ha, b, hb, hdiag, hrest⟩ := hstep
    let s' := (s.erase q).erase (conjPlace q)
    have hs' : s' ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hqs)
    have hrev : Function.Involutive (conjPlace : Places → Places) := placeConj_placeConj _
    have hstab (z : Places) : conjPlace z ∈ s' ↔ z ∈ s' := by
      have he : conjPlace z = q ↔ z = conjPlace q :=
        ⟨fun h => by rw [← h, hrev z], fun h => by rw [h, hrev q]⟩
      simp only [s', Finset.mem_erase, ne_eq, hrev.injective.eq_iff, he, hs]
      tauto
    have hdiag' (z : Places) (hz : z ∉ s') : (coords (a * g * b) z).IsDiag := by
      by_cases hzq : z = q
      · rwa [hzq]
      by_cases hzc : z = conjPlace q
      · rw [hzc]
        exact diagonal_at_conj c (a * g * b) q hdiag
      have hzs : z ∉ s := fun h => hz (by simp [s', hzq, hzc, h])
      obtain ⟨haz, hbz⟩ := hrest z hzq hzc
      simp only [map_mul, Units.val_mul, Pi.mul_apply, haz, hbz, one_mul, mul_one]
      exact hg z hzs
    obtain ⟨a', ha', b', hb', hdone⟩ := ih s' hs' hstab (a * g * b) hdiag'
    exact ⟨a' * a, mul_mem ha' ha, b * b', mul_mem hb hb', by simpa only [mul_assoc] using hdone⟩

end Diagonal

section Cartan

/-- **Cartan decomposition** `G(ℚ_p) = ⋃_{λ dominant} K_p λ(p) K_p` for an unramified chart. -/
theorem exists_cartan (hp : IsUnramifiedAt p K) (g : LocalPoints σ p) :
    ∃ μ ∈ dominant E K p n, ∃ k₁ ∈ c.level, ∃ k₂ ∈ c.level,
      g = k₁ * (c.cocharPoint μ : LocalPoints σ p) * k₂ := by
  obtain ⟨a, ha, b, hb, hdiag⟩ := exists_diagonal_in_double_coset c hp g
  have hT : a * g * b ∈ c.torus := (c.mem_torus_iff _).mpr hdiag
  obtain ⟨m, u, hu, htu⟩ := c.exists_cocharHom_mul_level hp ⟨a * g * b, hT⟩
  obtain ⟨w, hw⟩ := exists_smul_mem_dominant m
  set s : localWeylGroup E K p n := (w : localWeylGroup E K p n) with hs
  have hw' : s • m ∈ dominant E K p n := hw
  have hconj := weylPoint_conj_cocharPoint c s m
  have h1 : a * g * b = (c.cocharPoint m : LocalPoints σ p) * u := congrArg Subtype.val htu
  have h2 : (c.cocharPoint m : LocalPoints σ p) =
      (weylPoint c s)⁻¹ * (c.cocharPoint (s • m) : LocalPoints σ p) * weylPoint c s := by
    rw [← hconj]
    group
  refine ⟨s • m, hw', a⁻¹ * (weylPoint c s)⁻¹,
    mul_mem (inv_mem ha) (inv_mem (weylPoint_mem_level c s)),
    weylPoint c s * (u : LocalPoints σ p) * b⁻¹,
    mul_mem (mul_mem (weylPoint_mem_level c s) hu) (inv_mem hb), ?_⟩
  calc g = a⁻¹ * (a * g * b) * b⁻¹ := by group
    _ = a⁻¹ * ((c.cocharPoint m : LocalPoints σ p) * u) * b⁻¹ := by rw [h1]
    _ = _ := by
      rw [h2]
      group

end Cartan

end Langlands.Shimura.KottwitzUnramified.Satake
