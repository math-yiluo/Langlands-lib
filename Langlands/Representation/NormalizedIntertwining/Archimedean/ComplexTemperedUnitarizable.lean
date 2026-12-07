import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviComplexStandard
import Langlands.Representation.Archimedean.ComplexTemperedComplement

/-!
# Tempered blocks of `GL_n(ℂ)` are unitarizable

The `L²` form `⟨f, h⟩ = ∫_{U(n)} h(k) conj(f(k)) dk` on the `U(n)`-finite functions of the
complex standard module of a list of unitary characters is a `U(n)`-invariant positive definite
Hermitian form, skew for the action of `𝔤𝔩_n(ℂ)`. An irreducible admissible block of `GL_n(ℂ)`
with a tempered Langlands parameter is isomorphic to that standard module, so it is unitarizable.
See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate TensorProduct Manifold Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open ComplexGramFormula
open scoped Langlands.Archimedean.ComplexDuality

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `L²` form on `U(n)` as an invariant positive form on the `U(n)`-finite functions of the
complex standard module of `ds`: `⟨f, h⟩ = ∫_{U(n)} h(k) conj(f(k)) dk`, conjugate-linear in the
first argument as in Mathlib. -/
def complexStandardUnitaryForm (n : ℕ) (ds : List ComplexCharacterData) :
    InvariantPositiveForm (complexStandardRep n ds) where
  inner f h := ComplexPermutation.unitaryForm n ds h f
  conj_inner_symm f h := by
    change conj (ComplexPermutation.unitaryForm n ds f h) = ComplexPermutation.unitaryForm n ds h f
    rw [ComplexPermutation.unitaryForm_apply, ComplexPermutation.unitaryForm_apply,
      ← integral_conj]
    congr 1
    funext k
    simp only [map_mul, Complex.conj_conj]
    ring
  re_inner_nonneg f := by
    rw [ComplexPermutation.unitaryForm_apply]
    have hre : ∀ k : unitaryCompact ℂ n,
        (f : Langlands.GeneralLinear n ℂ → ℂ) k * conj ((f : Langlands.GeneralLinear n ℂ → ℂ) k) =
          ((‖(f : Langlands.GeneralLinear n ℂ → ℂ) k‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hre]
    rw [integral_complex_ofReal]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    exact integral_nonneg fun _ => by positivity
  add_left f g h := by
    change ComplexPermutation.unitaryForm n ds h (f + g) =
      ComplexPermutation.unitaryForm n ds h f + ComplexPermutation.unitaryForm n ds h g
    rw [map_add]
  smul_left f h c := by
    change ComplexPermutation.unitaryForm n ds h (c • f) =
      conj c * ComplexPermutation.unitaryForm n ds h f
    rw [LinearMap.map_smulₛₗ, smul_eq_mul]
  definite f hf := ComplexPermutation.unitaryForm_self_eq_zero ds f hf
  invariant k f h := ComplexPermutation.unitaryForm_invariant ds k h f

theorem complexStandardUnitaryForm_inner (n : ℕ) (ds : List ComplexCharacterData)
    (f h : ComplexPermutation.KF n ds) :
    (complexStandardUnitaryForm n ds).inner f h = ComplexPermutation.unitaryForm n ds h f :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Tempered complex standard modules are unitarizable.** If `ds` has length `n` and every
character of `ds` has exponent of real part `0`, the `L²` form on `U(n)` is skew for the action
of `𝔤𝔩_n(ℂ)` on the `U(n)`-finite functions of the standard module of `ds`. -/
theorem complexStandard_isUnitarizable_of_tempered {n : ℕ} {ds : List ComplexCharacterData}
    (hlen : ds.length = n) (htemp : ∀ d ∈ ds, d.exponent.re = 0) :
    IsComplexUnitarizableGKModule n (complexStandardRep n ds) (complexStandardLie n ds) := by
  refine ⟨complexStandardUnitaryForm n ds, fun X v w => ?_⟩
  have htemp' : ∀ d ∈ ds, ∀ e ∈ ds, d.exponent.re = e.exponent.re :=
    fun d hd e he => by rw [htemp d hd, htemp e he]
  have hr : (complexPositionExponent ds 0).re = 0 := by
    cases ds with
    | nil => rfl
    | cons d ds => exact htemp d List.mem_cons_self
  have hconst : ComplexTemperedComplement.detWeight (n := n)
      (-(2 * (complexPositionExponent ds 0).re)) = fun _ => 1 := by
    funext g
    simp [ComplexTemperedComplement.detWeight, hr]
  have hc : rightDerivative (matrixModel ℂ n) X
      (ComplexTemperedComplement.detWeight (n := n) (-(2 * (complexPositionExponent ds 0).re)))
      (1 : Langlands.GeneralLinear n ℂ) = 0 := by
    rw [hconst]
    simp [rightDerivative, mfderiv_const]
  have h := ComplexTemperedComplement.unitaryForm_lie_add hlen htemp' X w v
  rw [hc, neg_zero, zero_mul] at h
  rw [complexStandardUnitaryForm_inner, complexStandardUnitaryForm_inner, add_comm]
  exact h

/-- **Tempered blocks of `GL_n(ℂ)` are unitarizable.** Every irreducible admissible block of
`GL_n(ℂ)` that is tempered for `complexParameterSystem` is unitarizable for it. -/
theorem complex_isUnitarizable_of_isTemperedBlock (n : ℕ) (b : Block ℂ n)
    (hb : b.IsIrreducibleAdmissible) (ht : IsTemperedBlock complexParameterSystem b) :
    complexParameterSystem.IsUnitarizable b := by
  obtain ⟨ds, ⟨hlen, -, A, hA0, hA⟩, hzero⟩ := ht
  have htemp : ∀ d ∈ ds, d.exponent.re = 0 := hzero
  have hirr := complexTemperedStandardIrreducible n ds hlen
    (fun d hd e he => by rw [htemp d hd, htemp e he])
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    rcases hirr.2 (LinearMap.ker A)
      (fun k w hw => by rw [LinearMap.mem_ker, hA.map_rep, LinearMap.mem_ker.mp hw, map_zero])
      (fun X w hw => by rw [LinearMap.mem_ker, hA.map_lie, LinearMap.mem_ker.mp hw, map_zero])
      with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) hA0
  have hsurj : Function.Surjective A := by
    rw [← LinearMap.range_eq_top]
    rcases hb.1.2 (LinearMap.range A)
      (fun k w hw => by
        obtain ⟨v, rfl⟩ := hw
        exact ⟨_, hA.map_rep k v⟩)
      (fun X w hw => by
        obtain ⟨v, rfl⟩ := hw
        exact ⟨_, hA.map_lie X v⟩) with h | h
    · exact absurd (LinearMap.range_eq_bot.mp h) hA0
    · exact h
  let E := LinearEquiv.ofBijective A ⟨hinj, hsurj⟩
  have hErep : ∀ (k : Matrix.unitaryGroup (Fin n) ℂ) (v : b.KFinite),
      E.symm (b.gkRep k v) = complexStandardRep n ds k (E.symm v) := by
    intro k v
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    change b.gkRep k v = A (complexStandardRep n ds k (E.symm v))
    rw [hA.map_rep]
    change b.gkRep k v = b.gkRep k (E (E.symm v))
    rw [LinearEquiv.apply_symm_apply]
  have hElie : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (v : b.KFinite),
      E.symm (b.gkLie (1 ⊗ₜ X) v) = complexStandardLie n ds (1 ⊗ₜ X) (E.symm v) := by
    intro X v
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    change b.gkLie (1 ⊗ₜ X) v = A (complexStandardLie n ds (1 ⊗ₜ X) (E.symm v))
    rw [hA.map_lie]
    change b.gkLie (1 ⊗ₜ X) v = b.gkLie (1 ⊗ₜ X) (E (E.symm v))
    rw [LinearEquiv.apply_symm_apply]
  let T : b.gkRep.IntertwiningMap (complexStandardRep n ds) :=
    { toLinearMap := E.symm.toLinearMap
      isIntertwining' := fun k => LinearMap.ext (hErep k) }
  obtain ⟨β, hβ⟩ := complexStandard_isUnitarizable_of_tempered hlen htemp
  refine ⟨β.comap T E.symm.injective, fun X v w => ?_⟩
  change β.inner (E.symm (b.gkLie (1 ⊗ₜ X) v)) (E.symm w) +
    β.inner (E.symm v) (E.symm (b.gkLie (1 ⊗ₜ X) w)) = 0
  rw [hElie, hElie]
  exact hβ X (E.symm v) (E.symm w)

end Langlands.NormalizedIntertwining.Archimedean
