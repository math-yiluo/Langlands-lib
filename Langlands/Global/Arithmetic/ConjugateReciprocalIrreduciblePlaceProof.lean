import Langlands.Global.Arithmetic.ConjugateReciprocalIrreduciblePlaceStatement
import Langlands.Global.Arithmetic.PolynomialFactorizationNeighborhood
import Langlands.Global.Arithmetic.ChebotarevPrimeRealizationProof
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # A place forcing irreducibility of conjugate-reciprocal polynomials: proof

`Langlands.Global.conjugateReciprocalIrreduciblePlace` proves
`Langlands.Global.ConjugateReciprocalIrreduciblePlaceStatement`. One finite place `p` suffices:
Chebotarev's theorem gives `p` outside the finite set with an embedding `ι : E → F_p` over `F`
for which `ι(z)` is an `n`-th power, a rescaled Eisenstein polynomial gives an irreducible
polynomial `φ` over `F_p` with constant term `(-1)ⁿ ι(z)`, and the local polynomial has the
components `(φ, φ*)` under `F_p ⊗[F] E ≅ F_p × F_p`. -/

noncomputable section

open scoped TensorProduct
open Polynomial

namespace Langlands.Global

namespace ConjugateReciprocal

open Langlands.GroupScheme.SU3Root

universe u v w

section LocalAssembly

variable {F : Type u} {E : Type v} {K : Type w} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [Field K] [Algebra F K]

/-- The pair of coefficient maps `a ⊗ e ↦ (a ι(e), a ι(ē))` attached to an embedding
`ι : E → K` over `F`. -/
def splitMap (ι : E →ₐ[F] K) : K ⊗[F] E →ₐ[K] K × K :=
  (Algebra.TensorProduct.lift (Algebra.ofId K K) ι fun _ _ => mul_comm _ _).prod
    (Algebra.TensorProduct.lift (Algebra.ofId K K) (ι.comp (conjugation F E).toAlgHom)
      fun _ _ => mul_comm _ _)

theorem splitMap_tmul (ι : E →ₐ[F] K) (a : K) (e : E) :
    splitMap ι (a ⊗ₜ e) = (a * ι e, a * ι (conjugation F E e)) := rfl

/-- The map `a ⊗ e ↦ a ⊗ ē` becomes the exchange of the two coordinates. -/
theorem splitMap_conj (ι : E →ₐ[F] K) (x : K ⊗[F] E) :
    splitMap ι (Algebra.TensorProduct.map (AlgHom.id K K) (conjugation F E).toAlgHom x) =
      (splitMap ι x).swap := by
  induction x using TensorProduct.inductionOn with
  | tmul a e =>
    rw [Algebra.TensorProduct.map_tmul, splitMap_tmul, splitMap_tmul]
    simp [conjugation_involutive F E e]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    rfl

/-- `splitMap ι : K ⊗[F] E → K × K` is bijective: its image contains `(1, 0)` and `(1, 1)`,
and both sides have dimension two over `K`. -/
theorem splitMap_bijective (ι : E →ₐ[F] K) (b : Module.Basis (Fin 2) F E) :
    Function.Bijective (splitMap ι) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : E, conjugation F E θ ≠ θ := by
    by_contra! h
    exact conjugation_ne_one F E (AlgEquiv.ext h)
  have hδ : ι θ - ι (conjugation F E θ) ≠ 0 :=
    sub_ne_zero.mpr fun h => hθ (ι.injective h).symm
  set δ := ι θ - ι (conjugation F E θ) with hδdef
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : K ⊗[F] E, splitMap ι e₁ = (1, 0) := by
    refine ⟨δ⁻¹ ⊗ₜ θ - (δ⁻¹ * ι (conjugation F E θ)) ⊗ₜ 1, ?_⟩
    simp only [map_sub, splitMap_tmul, map_one, mul_one]
    ext
    · change δ⁻¹ * ι θ - δ⁻¹ * ι (conjugation F E θ) = 1
      rw [← mul_sub, inv_mul_cancel₀ hδ]
    · change δ⁻¹ * ι (conjugation F E θ) - δ⁻¹ * ι (conjugation F E θ) = 0
      exact sub_self _
  have hsurj : Function.Surjective (splitMap ι) := by
    rintro ⟨x, y⟩
    refine ⟨x • e₁ + y • (1 - e₁), ?_⟩
    rw [map_add, map_smul, map_smul, map_sub, map_one, he₁]
    ext <;> simp
  have : Module.Finite K (K ⊗[F] E) := Module.Finite.of_basis (Algebra.TensorProduct.basis K b)
  have hrank : Module.finrank K (K ⊗[F] E) = Module.finrank K (K × K) := by
    rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis K b), Module.finrank_prod,
      Module.finrank_self]
    rfl
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (splitMap ι).toLinearMap)).mpr hsurj, hsurj⟩

/-- The local assembly: an irreducible polynomial `φ` over `K` with constant term `(-1)ⁿ ι(z)`
and an open set of coefficients forcing irreducibility give the local conjugate-reciprocal
polynomial with components `(φ, φ*)` and the open coordinate condition. -/
theorem exists_local_conjugateReciprocal (z : E) (hz : z * conjugation F E z = 1) (n : ℕ)
    (b : Module.Basis (Fin 2) F E) [TopologicalSpace K] [IsTopologicalRing K]
    (ι : E →ₐ[F] K) (φ : K[X]) (hφ : φ.Monic) (hd : φ.natDegree = n)
    (h0 : φ.coeff 0 = (-1) ^ n * ι z) (V : Set (Fin n → K)) (hV : IsOpen V)
    (hφV : (fun i : Fin n => φ.coeff i) ∈ V)
    (hirr : ∀ g : K[X], g.Monic → g.natDegree = n → (fun i : Fin n => g.coeff i) ∈ V →
      Irreducible g) :
    ∃ (f : (K ⊗[F] E)[X]) (U : Set (Fin n → Fin 2 → K)),
      f.Monic ∧ f.natDegree = n ∧
      (∀ i ≤ n, f.coeff (n - i) =
        (-1) ^ n * ((1 : K) ⊗ₜ[F] z) *
          Algebra.TensorProduct.map (AlgHom.id K K) (conjugation F E).toAlgHom (f.coeff i)) ∧
      IsOpen U ∧
      (fun (i : Fin n) (j : Fin 2) => (Algebra.TensorProduct.basis K b).repr (f.coeff i) j) ∈ U ∧
      ∀ g : E[X], g.Monic → g.natDegree = n →
        (∀ i ≤ n, g.coeff (n - i) = (-1) ^ n * z * conjugation F E (g.coeff i)) →
        (fun (i : Fin n) (j : Fin 2) => (Algebra.TensorProduct.basis K b).repr
          ((1 : K) ⊗ₜ[F] g.coeff i) j) ∈ U →
        Irreducible g := by
  classical
  let Φ : K ⊗[F] E ≃ₐ[K] K × K := AlgEquiv.ofBijective (splitMap ι) (splitMap_bijective ι b)
  have hΦ (x : K ⊗[F] E) : Φ x = splitMap ι x := rfl
  have hsum (y : K ⊗[F] E) :
      ∑ j, (Algebra.TensorProduct.basis K b).repr y j * ι (b j) = (splitMap ι y).1 := by
    conv_rhs => rw [← (Algebra.TensorProduct.basis K b).sum_repr y]
    simp [Algebra.TensorProduct.basis_apply, splitMap_tmul]
  have hzz : ι z * ι (conjugation F E z) = 1 := by rw [← map_mul, hz, map_one]
  have hsq : ((-1 : K) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  let ψ : K[X] := C ((-1) ^ n * ι (conjugation F E z)) * reflect n φ
  have hψ (i : ℕ) : ψ.coeff i = (-1) ^ n * ι (conjugation F E z) * φ.coeff (revAt n i) := by
    change (C ((-1) ^ n * ι (conjugation F E z)) * reflect n φ).coeff i = _
    rw [coeff_C_mul, coeff_reflect]
  have hφhigh (i : ℕ) (hi : n < i) : φ.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (hd ▸ hi)
  have hψhigh (i : ℕ) (hi : n < i) : ψ.coeff i = 0 := by
    rw [hψ, revAt_eq_self_of_lt hi, hφhigh i hi, mul_zero]
  have hφn : φ.coeff n = 1 := hd ▸ hφ.coeff_natDegree
  have hψn : ψ.coeff n = 1 := by
    rw [hψ, revAt_le le_rfl, Nat.sub_self, h0]
    linear_combination ((-1 : K) ^ n) ^ 2 * hzz + hsq
  let P : (K × K)[X] := φ.map (algebraMap K (K × K)) * C (1, 0) +
    ψ.map (algebraMap K (K × K)) * C (0, 1)
  have hP (i : ℕ) : P.coeff i = (φ.coeff i, ψ.coeff i) := by
    simp only [P, coeff_add, coeff_mul_C, coeff_map]
    ext <;> simp
  let f : (K ⊗[F] E)[X] := P.map (Φ.symm : K × K →ₐ[K] K ⊗[F] E).toRingHom
  have hf (i : ℕ) : splitMap ι (f.coeff i) = (φ.coeff i, ψ.coeff i) := by
    rw [← hΦ]
    simp only [f, coeff_map]
    change Φ (Φ.symm (P.coeff i)) = _
    rw [AlgEquiv.apply_symm_apply, hP]
  have hfn : f.coeff n = 1 := by
    apply Φ.injective
    rw [hΦ, hf, map_one, hφn, hψn]
    rfl
  have hfhigh (i : ℕ) (hi : n < i) : f.coeff i = 0 := by
    apply Φ.injective
    rw [hΦ, hf, map_zero, hφhigh i hi, hψhigh i hi]
    rfl
  have hfdeg : f.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr hfhigh
  have : Nontrivial (K ⊗[F] E) := Φ.symm.injective.nontrivial
  let U : Set (Fin n → Fin 2 → K) :=
    (fun x : Fin n → Fin 2 → K => fun i => ∑ j, x i j * ι (b j)) ⁻¹' V
  have hU : IsOpen U := hV.preimage (by fun_prop)
  refine ⟨f, U, monic_of_natDegree_le_of_coeff_eq_one n hfdeg hfn,
    natDegree_eq_of_le_of_coeff_ne_zero hfdeg (by rw [hfn]; exact one_ne_zero), ?_, hU, ?_, ?_⟩
  · intro i hi
    apply Φ.injective
    rw [hΦ, hΦ, map_mul, map_mul, map_pow, map_neg, map_one, splitMap_conj, hf, hf,
      splitMap_tmul]
    have hrev : revAt n (n - i) = i := by rw [revAt_le (Nat.sub_le n i), Nat.sub_sub_self hi]
    ext
    · simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_neg, Prod.fst_one, Prod.fst_swap]
      rw [hψ, revAt_le hi]
      linear_combination (-(φ.coeff (n - i))) * ((-1 : K) ^ n) ^ 2 * hzz - φ.coeff (n - i) * hsq
    · simp only [Prod.snd_mul, Prod.pow_snd, Prod.snd_neg, Prod.snd_one, Prod.snd_swap]
      rw [hψ, hrev]
      ring
  · change (fun i : Fin n => ∑ j, (Algebra.TensorProduct.basis K b).repr (f.coeff i) j * ι (b j))
      ∈ V
    simp_rw [hsum, hf]
    exact hφV
  · intro g hgm hgd _ hgU
    change (fun i : Fin n => ∑ j, (Algebra.TensorProduct.basis K b).repr
      ((1 : K) ⊗ₜ[F] g.coeff i) j * ι (b j)) ∈ V at hgU
    simp_rw [hsum, splitMap_tmul, one_mul] at hgU
    have hgV : (fun i : Fin n => (g.map (ι : E →+* K)).coeff i) ∈ V := by
      simp only [coeff_map]
      exact hgU
    have hirrg := hirr (g.map (ι : E →+* K)) (hgm.map _) (by rw [natDegree_map]; exact hgd) hgV
    exact hgm.isPrimitive.irreducible_of_irreducible_map_of_injective
      (ι : E →+* K).injective hirrg

end LocalAssembly

section Completion

open IsDedekindDomain AdelicFunctoriality
open scoped NumberField FiniteExtension

variable {F : Type u} [Field F] [NumberField F]

/-- Over the completion at a finite place, every nonzero `t` gives an irreducible monic
polynomial of degree `n` with constant term `(-1)ⁿ tⁿ`: an Eisenstein polynomial
`Xⁿ + π X + π` taken at `t⁻¹ X - 1` and rescaled. -/
theorem exists_irreducible_coeff_zero (p : FinitePlace F) (n : ℕ) (hn : 0 < n)
    (t : FiniteCompletion F p) (ht : t ≠ 0) :
    ∃ φ : (FiniteCompletion F p)[X], φ.Monic ∧ φ.natDegree = n ∧ Irreducible φ ∧
      φ.coeff 0 = (-1) ^ n * t ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rcases m with _ | m
  · refine ⟨X - C t, monic_X_sub_C t, natDegree_X_sub_C t, irreducible_X_sub_C t, ?_⟩
    simp
  let O := p.adicCompletionIntegers F
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let η : O[X] := X ^ (m + 2) + (C π * X + C π)
  have hlower : (C π * X + C π).degree < ((m + 2 : ℕ) : WithBot ℕ) := by
    refine (degree_linear_le).trans_lt ?_
    exact_mod_cast (by omega : 1 < m + 2)
  have hm : η.Monic := monic_X_pow_add hlower
  have hd : η.natDegree = m + 2 := by
    unfold η
    exact natDegree_add_eq_left_of_degree_lt (by simpa only [degree_X_pow] using hlower)
      |>.trans (natDegree_X_pow _)
  let I := IsLocalRing.maximalIdeal O
  have hπI : π ∈ I := (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit
  have h0 : η.coeff 0 = π := by simp [η, coeff_X_pow]
  have h1 : η.coeff 1 = π := by simp [η, coeff_X_pow]
  have hπI2 : π ∉ I ^ 2 := by
    change π ∉ (IsLocalRing.maximalIdeal O) ^ 2
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨a, ha⟩
    have h1 : 1 = π * a :=
      mul_left_cancel₀ hπ.ne_zero (by simpa only [mul_one, ← mul_assoc, ← pow_two] using ha)
    exact hπ.not_isUnit (isUnit_of_dvd_one ⟨a, h1⟩)
  have he : η.IsEisensteinAt I := by
    apply hm.isEisensteinAt_of_mem_of_notMem (Ideal.IsPrime.ne_top inferInstance)
    · intro i hi
      by_cases hi0 : i = 0
      · simpa [hi0, h0] using hπI
      by_cases hi1 : i = 1
      · simpa [hi1, h1] using hπI
      have hin : i ≠ m + 2 := (hd ▸ hi).ne
      have hcoeff : η.coeff i = 0 := by
        simp [η, coeff_X_pow, coeff_X, coeff_C, hin, hi0, Ne.symm hi1]
      rw [hcoeff]
      exact Ideal.zero_mem I
    · rwa [h0]
  let ψ : (FiniteCompletion F p)[X] := η.map (algebraMap O (FiniteCompletion F p))
  have hψi : Irreducible ψ := (hm.irreducible_iff_irreducible_map_fraction_map (K := FiniteCompletion F p)).mp
    (he.irreducible inferInstance hm.isPrimitive (by omega))
  have hψm : ψ.Monic := hm.map _
  have hψd : ψ.natDegree = m + 2 := by rw [hm.natDegree_map, hd]
  have hψe : ψ.eval (-1) = (-1) ^ (m + 2) := by
    simp only [ψ, η, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, map_X, map_C,
      eval_add, eval_pow, eval_mul, eval_X, eval_C]
    ring
  have hti : t⁻¹ ≠ 0 := inv_ne_zero ht
  let : Invertible t⁻¹ := invertibleOfNonzero hti
  let q : (FiniteCompletion F p)[X] := C t⁻¹ * X + C (-1)
  have hq : q.natDegree = 1 := natDegree_linear hti
  have hcomp : algEquivCMulXAddC t⁻¹ (-1) ψ = ψ.comp q := by
    simp [algEquivCMulXAddC_apply, q, comp_eq_aeval]
  let φ : (FiniteCompletion F p)[X] := C (t ^ (m + 2)) * ψ.comp q
  have htn : t ^ (m + 2) ≠ 0 := pow_ne_zero _ ht
  have hφd : φ.natDegree = m + 2 := by
    rw [natDegree_C_mul htn, natDegree_comp, hq, hψd, mul_one]
  refine ⟨φ, ?_, hφd, ?_, ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hq]; exact one_ne_zero),
      hψm.leadingCoeff, leadingCoeff_linear hti, hψd, one_mul, inv_pow, mul_inv_cancel₀ htn]
  · rw [irreducible_isUnit_mul (isUnit_C.mpr htn.isUnit), ← hcomp]
    exact hψi.map _
  · rw [coeff_C_mul, coeff_zero_eq_eval_zero, eval_comp]
    simp only [q, eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add]
    rw [hψe]
    ring

/-- At a finite place, an irreducible monic polynomial has an open neighborhood of its
lower coefficients in which every monic polynomial of the same degree is irreducible. -/
theorem exists_irreducible_open (p : FinitePlace F) (n : ℕ) (φ : (FiniteCompletion F p)[X])
    (hφ : φ.Monic) (hd : φ.natDegree = n) (hirr : Irreducible φ) :
    ∃ V : Set (Fin n → FiniteCompletion F p), IsOpen V ∧ (fun i : Fin n => φ.coeff i) ∈ V ∧
      ∀ g : (FiniteCompletion F p)[X], g.Monic → g.natDegree = n →
        (fun i : Fin n => g.coeff i) ∈ V → Irreducible g := by
  set K := FiniteCompletion F p
  let : NontriviallyNormedField K := Valued.toNontriviallyNormedField K (WithZero (Multiplicative ℤ))
  let : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (Valued.isNonarchimedean_norm K (WithZero (Multiplicative ℤ)))
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let r := FieldRealization.irreducibleCoefficientNeighborhood_nonarchimedean φ hφ hirr
  refine ⟨{x | ∀ i, ‖x i - φ.coeff i‖ < r.1}, ?_, ?_, ?_⟩
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  · intro i
    simpa using r.2.1
  · intro g hg hgd hgV
    refine r.2.2 g hg (hgd.trans hd.symm) fun i => ?_
    rcases lt_trichotomy i n with h | rfl | h
    · exact hgV ⟨i, h⟩
    · rw [← hgd, hg.coeff_natDegree, hgd, ← hd, hφ.coeff_natDegree, sub_self, norm_zero]
      exact r.2.1
    · rw [coeff_eq_zero_of_natDegree_lt (hgd ▸ h), coeff_eq_zero_of_natDegree_lt (hd ▸ h),
        sub_self, norm_zero]
      exact r.2.1

private theorem localDegree_eq_one_of_identity_frobenius {L : Type v} [Field L] [NumberField L]
    [Algebra F L] (p : HeightOneSpectrum (𝓞 F)) (q : HeightOneSpectrum (𝓞 L))
    [q.asIdeal.LiesOver p.asIdeal] [Algebra.IsUnramifiedAt (𝓞 F) q.asIdeal]
    (hf : (NumberField.RingOfIntegers.mapAlgHom (1 : L ≃ₐ[F] L)).IsArithFrobAt q.asIdeal) :
    Module.finrank (p.adicCompletion F) (q.adicCompletion L) = 1 := by
  classical
  let : Field (𝓞 F ⧸ p.asIdeal) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ q.asIdeal) := Ideal.Quotient.field _
  let : Fintype (𝓞 F ⧸ p.asIdeal) := Fintype.ofFinite _
  let frob := FiniteField.frobeniusAlgHom (𝓞 F ⧸ p.asIdeal) (𝓞 L ⧸ q.asIdeal)
  have hfrob : frob = 1 := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy := hf.mk_apply y
    rw [← q.asIdeal.over_def p.asIdeal, Nat.card_eq_fintype_card] at hy
    exact hy.symm
  rw [localDegree_eq, Ideal.ramificationIdx_eq_one, one_mul,
    Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal q.asIdeal,
    ← FiniteField.orderOf_frobeniusAlgHom, show orderOf frob = 1 by rw [hfrob, orderOf_one]]

/-- A finite Galois extension `M/F` of number fields embeds over `F` into the completion of `F`
at some finite place outside any finite set: Chebotarev gives an unramified place with
identity Frobenius, where the local degree is one. -/
theorem exists_algHom_finiteCompletion (M : Type v) [Field M] [NumberField M] [Algebra F M]
    [IsGalois F M] (S : Finset (FinitePlace F)) :
    ∃ p : FinitePlace F, p ∉ S ∧ Nonempty (M →ₐ[F] FiniteCompletion F p) := by
  obtain ⟨p, hp, q, hq, hu, hf⟩ := chebotarevPrimeRealizationStatement F M 1 S
  have : q.asIdeal.LiesOver p.asIdeal := hq
  have : Algebra.IsUnramifiedAt (𝓞 F) q.asIdeal := hu
  let e : p.adicCompletion F ≃ₐ[p.adicCompletion F] q.adicCompletion M :=
    AlgEquiv.ofBijective (Algebra.ofId _ _)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
        (localDegree_eq_one_of_identity_frobenius p q hf))
  let w : FinitePlacesAbove M p := ⟨q, inferInstance⟩
  let f : p.adicCompletion F ⊗[F] M →ₐ[p.adicCompletion F] p.adicCompletion F :=
    e.symm.toAlgHom.comp ((Pi.evalAlgHom _ _ w).comp (finiteTensorMap p))
  exact ⟨p, hp, ⟨(f.restrictScalars F).comp Algebra.TensorProduct.includeRight⟩⟩

/-- Outside any finite set there is a finite place `p` and an embedding `ι : E → F_p` over `F`
with `ι(z)` an `n`-th power: apply the previous result to the normal closure of a splitting
field of `Xⁿ - z` over `E`. -/
theorem exists_finitePlace_root {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E]
    (z : E) (n : ℕ) (hn : 0 < n) (S : Finset (FinitePlace F)) :
    ∃ p : FinitePlace F, p ∉ S ∧ ∃ (ι : E →ₐ[F] FiniteCompletion F p)
      (t : FiniteCompletion F p), t ^ n = ι z := by
  classical
  let L := (X ^ n - C z : E[X]).SplittingField
  obtain ⟨w, hw⟩ : ∃ w : L, w ^ n = algebraMap E L z := by
    have hs := SplittingField.splits (X ^ n - C z : E[X])
    have hdeg : ((X ^ n - C z : E[X]).map (algebraMap E L)).degree ≠ 0 := by
      rw [degree_map, degree_X_pow_sub_C hn]
      exact_mod_cast hn.ne'
    obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero hdeg
    refine ⟨a, ?_⟩
    simpa [sub_eq_zero] using ha
  let Ω := AlgebraicClosure L
  let M := IntermediateField.normalClosure F L Ω
  have : FiniteDimensional F L := Module.Finite.trans E L
  have : NumberField M := NumberField.of_module_finite F M
  have : IsGalois F M := {}
  obtain ⟨p, hp, ⟨ψ⟩⟩ := exists_algHom_finiteCompletion M S
  let j : E →ₐ[F] M := (IsScalarTower.toAlgHom F L M).comp (IsScalarTower.toAlgHom F E L)
  refine ⟨p, hp, ψ.comp j, ψ (algebraMap L M w), ?_⟩
  rw [← map_pow, ← map_pow, hw]
  rfl

end Completion

end ConjugateReciprocal

open ConjugateReciprocal

/-- **A place forcing irreducibility of conjugate-reciprocal polynomials.** For a separable
quadratic extension `E/F` of a number field, `z z̄ = 1`, `n > 0`, a basis `b` and a finite set
`S` of places, some finite place `v ∉ S` carries a local conjugate-reciprocal polynomial and an
open coefficient condition forcing irreducibility of global conjugate-reciprocal polynomials. -/
theorem conjugateReciprocalIrreduciblePlace :
    ConjugateReciprocalIrreduciblePlaceStatement.{u} := by
  intro F E _ _ _ _ _ _ z hz n hn b S
  have : FiniteDimensional F E := .of_finrank_pos (by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]; decide)
  obtain ⟨p, hp, ι, t, ht⟩ :=
    exists_finitePlace_root z n hn (S.preimage Sum.inr Sum.inr_injective.injOn)
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one hz
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at ht
    exact hz0 (ι.injective (ht.symm.trans (map_zero ι).symm))
  obtain ⟨φ, hφm, hφd, hφi, hφ0⟩ := exists_irreducible_coeff_zero p n hn t ht0
  obtain ⟨V, hV, hφV, hVirr⟩ := exists_irreducible_open p n φ hφm hφd hφi
  refine ⟨Sum.inr p, fun h => hp (Finset.mem_preimage.mpr h), ?_⟩
  exact exists_local_conjugateReciprocal (K := FiniteCompletion F p) z hz n b ι φ hφm hφd
    (by rw [hφ0, ht]) V hV hφV hVirr

end Langlands.Global
