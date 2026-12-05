import Langlands.Representation.Archimedean.GKModuleConjugation
import Langlands.Shimura.Unitary.SimilitudeAutomorphicForms
import Langlands.Shimura.Unitary.SimilitudeHarishChandraPair
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Complex conjugation on the similitude group: `𝔤_ℂ`, `U(𝔤_ℂ)` and automorphic forms

Let `GG` be the similitude group of a central simple unitary datum `D` with Harris charts `C`,
`𝔤_ℂ = ℂ ⊗_ℝ 𝔤` its complexified Lie algebra (`D.complexLieAlgebra`) and `𝒜(GG)` its
automorphic forms (`D.automorphicForms C`, module `Langlands.Shimura.Unitary.SimilitudeAutomorphicForms`).
This file proves that complex conjugation is compatible with all the structure used to define
cohomological automorphic finite parts:

* `complexLieConj`: the conjugate-linear map `z ⊗ X ↦ z̄ ⊗ X` of `𝔤_ℂ`; it is a conjugation of the
  pair data `(𝔤_ℂ, K_∞)` (`isConjugation_archimedeanPair`, in the sense of
  `Langlands.Archimedean.HarishChandraPair.IsConjugation`);
* `envelopingConj`: its extension to a conjugate-linear ring involution of `U(𝔤_ℂ)`, which
  preserves the centre `Z(𝔤_ℂ)` (`centerConj`);
* `smoothConj`: pointwise conjugation `φ ↦ φ̄` of smooth functions on `GG(ℝ) × GG(𝔸_f)`; it
  commutes with right translations, satisfies `R(x) φ̄ = conj(R(x̄) φ)` for `x ∈ 𝔤_ℂ`
  (`smoothConj_smoothLie`) and intertwines the action of `U(𝔤_ℂ)` with `envelopingConj`;
* `automorphicConj`: `φ ↦ φ̄` preserves the automorphic forms, and on them it is a
  conjugate-linear bijection (`automorphicConjEquiv`) commuting with right translation by
  `K_∞` and by `GG(𝔸_f)` and carrying `R(x)` to `R(x̄)`.

See `SimilitudeComplexConjugation.md`.
-/

noncomputable section

open scoped TensorProduct ComplexConjugate
open NumberField Algebra

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CentralSimpleUnitaryData

open AlgebraInvolution Langlands.FiniteVectors Langlands.Archimedean

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-! ### Complex conjugation of `𝔤_ℂ` -/

/-- **Complex conjugation of `𝔤_ℂ = ℂ ⊗_ℝ 𝔤`**: `z ⊗ X ↦ z̄ ⊗ X`, a conjugate-linear map. -/
def complexLieConj : D.complexLieAlgebra →ₛₗ[starRingEnd ℂ] D.complexLieAlgebra where
  toFun x := TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id x
  map_add' x y := map_add _ x y
  map_smul' c x := by
    induction x using TensorProduct.inductionOn with
    | tmul z X =>
      rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.smul_tmul']
      congr 1
      change conj (c * z) = conj c * conj z
      rw [_root_.map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

omit [IsScalarTower E K A] in
@[simp] theorem complexLieConj_tmul (z : ℂ) (X : D.realLieAlgebra) :
    D.complexLieConj (z ⊗ₜ X) = conj z ⊗ₜ X :=
  rfl

omit [IsScalarTower E K A] in
theorem complexLieConj_complexLieConj (x : D.complexLieAlgebra) :
    D.complexLieConj (D.complexLieConj x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z X => rw [complexLieConj_tmul, complexLieConj_tmul, Complex.conj_conj]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

omit [IsScalarTower E K A] in
theorem complexLieConj_lie (x y : D.complexLieAlgebra) :
    D.complexLieConj ⁅x, y⁆ = ⁅D.complexLieConj x, D.complexLieConj y⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    induction y using TensorProduct.inductionOn with
    | tmul w Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, complexLieConj_tmul, complexLieConj_tmul,
        complexLieConj_tmul, LieAlgebra.ExtendScalars.bracket_tmul, _root_.map_mul]
    | add y y' hy hy' => rw [LieRing.lie_add, map_add, map_add, LieRing.lie_add, hy, hy']
  | add x x' hx hx' => rw [LieRing.add_lie, map_add, map_add, LieRing.add_lie, hx, hx']

omit [IsScalarTower E K A] in
theorem complexLieConj_complexAdjoint (k : D.rationalInvolution.Points ℝ)
    (x : D.complexLieAlgebra) :
    D.complexLieConj (D.complexAdjoint k x) = D.complexAdjoint k (D.complexLieConj x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [complexAdjoint_tmul, complexLieConj_tmul, complexLieConj_tmul, complexAdjoint_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- Complex conjugation preserves `𝔨_ℂ`, which is spanned by the real vectors `1 ⊗ X`,
`X ∈ 𝔨`. -/
theorem complexLieConj_mem_complexArchimedeanCentralizerLie {x : D.complexLieAlgebra}
    (hx : x ∈ D.complexArchimedeanCentralizerLie C) :
    D.complexLieConj x ∈ D.complexArchimedeanCentralizerLie C := by
  let S : LieSubalgebra ℂ D.complexLieAlgebra :=
    { carrier := {y | D.complexLieConj y ∈ D.complexArchimedeanCentralizerLie C}
      add_mem' := fun {a b} ha hb => by
        change D.complexLieConj (a + b) ∈ D.complexArchimedeanCentralizerLie C
        rw [map_add]
        exact add_mem ha hb
      zero_mem' := by
        change D.complexLieConj 0 ∈ D.complexArchimedeanCentralizerLie C
        rw [map_zero]
        exact zero_mem _
      smul_mem' := fun c a ha => by
        change D.complexLieConj (c • a) ∈ D.complexArchimedeanCentralizerLie C
        rw [map_smulₛₗ]
        exact (D.complexArchimedeanCentralizerLie C).smul_mem _ ha
      lie_mem' := fun {a b} ha hb => by
        change D.complexLieConj ⁅a, b⁆ ∈ D.complexArchimedeanCentralizerLie C
        rw [complexLieConj_lie]
        exact (D.complexArchimedeanCentralizerLie C).lie_mem ha hb }
  have hle : D.complexArchimedeanCentralizerLie C ≤ S := by
    rw [complexArchimedeanCentralizerLie, LieSubalgebra.lieSpan_le]
    rintro _ ⟨X, rfl⟩
    change D.complexLieConj ((1 : ℂ) ⊗ₜ[ℝ] (X : D.realLieAlgebra)) ∈
      D.complexArchimedeanCentralizerLie C
    rw [complexLieConj_tmul, _root_.map_one]
    exact LieSubalgebra.subset_lieSpan ⟨X, rfl⟩
  exact hle hx

/-- **Complex conjugation is a conjugation of the pair `(𝔤_ℂ, K_∞)`**: `z ⊗ X ↦ z̄ ⊗ X` is an
involution respecting brackets, preserving `𝔨_ℂ`, commuting with `Ad(k) ⊗ 1` and fixing the
tangent vectors `1 ⊗ X`. -/
theorem isConjugation_archimedeanPair :
    (D.archimedeanPair C).IsConjugation D.complexLieConj where
  involutive := D.complexLieConj_complexLieConj
  map_lie := D.complexLieConj_lie
  mem_kAlgebra _ hx := D.complexLieConj_mem_complexArchimedeanCentralizerLie C hx
  ad_comm k x := D.complexLieConj_complexAdjoint _ x
  tangent_fixed γ x hx := by
    obtain ⟨-, X, rfl, -⟩ := hx
    rw [complexLieConj_tmul, _root_.map_one]

/-! ### Complex conjugation of `U(𝔤_ℂ)` -/

/-- `U(𝔤_ℂ)` with complex scalars acting through their conjugates. -/
def ConjEnvelopingAlgebra : Type w := D.EnvelopingAlgebra

instance conjEnvelopingRing : Ring D.ConjEnvelopingAlgebra :=
  inferInstanceAs (Ring D.EnvelopingAlgebra)

instance conjEnvelopingAlgebra : Algebra ℂ D.ConjEnvelopingAlgebra :=
  RingHom.toAlgebra' ((algebraMap ℂ D.EnvelopingAlgebra).comp (starRingEnd ℂ) :
      ℂ →+* D.ConjEnvelopingAlgebra)
    (fun c x => Algebra.commutes (R := ℂ) (A := D.EnvelopingAlgebra) (conj c) x)

/-- The conjugated generators `x ↦ ι(x̄)`, a Lie algebra map into the conjugate algebra. -/
def conjGenerator : D.complexLieAlgebra →ₗ⁅ℂ⁆ D.ConjEnvelopingAlgebra where
  toFun x := (UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj x) : D.EnvelopingAlgebra)
  map_add' x y := by
    change UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj (x + y)) =
      UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj x) +
        UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj y)
    rw [map_add, map_add]
  map_smul' c x := by
    change UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj (c • x)) =
      algebraMap ℂ D.EnvelopingAlgebra (conj c) *
        UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj x)
    rw [map_smulₛₗ, ← Algebra.smul_def]
    exact map_smul (UniversalEnvelopingAlgebra.ι ℂ) (conj c) (D.complexLieConj x)
  map_lie' := by
    intro x y
    change UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj ⁅x, y⁆) =
      UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj x) *
          UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj y) -
        UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj y) *
          UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj x)
    rw [complexLieConj_lie, LieHom.map_lie, LieRing.of_associative_ring_bracket]

/-- **Complex conjugation of `U(𝔤_ℂ)`**, the ring endomorphism extending `ι(x) ↦ ι(x̄)`. -/
def envelopingConj : D.EnvelopingAlgebra →+* D.EnvelopingAlgebra :=
  ((UniversalEnvelopingAlgebra.lift ℂ D.conjGenerator).toRingHom :
    D.EnvelopingAlgebra →+* D.ConjEnvelopingAlgebra)

omit [IsScalarTower E K A] in
@[simp] theorem envelopingConj_ι (x : D.complexLieAlgebra) :
    D.envelopingConj (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ (D.complexLieConj x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ D.conjGenerator x

omit [IsScalarTower E K A] in
@[simp] theorem envelopingConj_algebraMap (c : ℂ) :
    D.envelopingConj (algebraMap ℂ D.EnvelopingAlgebra c) =
      algebraMap ℂ D.EnvelopingAlgebra (conj c) :=
  (UniversalEnvelopingAlgebra.lift ℂ D.conjGenerator).commutes c

omit [IsScalarTower E K A] in
theorem envelopingConj_envelopingConj (u : D.EnvelopingAlgebra) :
    D.envelopingConj (D.envelopingConj u) = u := by
  let Ψ : D.EnvelopingAlgebra →ₐ[ℂ] D.EnvelopingAlgebra :=
    { D.envelopingConj.comp D.envelopingConj with
      commutes' := fun c => by
        change D.envelopingConj (D.envelopingConj (algebraMap ℂ _ c)) = algebraMap ℂ _ c
        rw [envelopingConj_algebraMap, envelopingConj_algebraMap, Complex.conj_conj] }
  have h : Ψ = AlgHom.id ℂ D.EnvelopingAlgebra := by
    apply UniversalEnvelopingAlgebra.hom_ext ℂ
    apply LieHom.ext
    intro x
    change D.envelopingConj (D.envelopingConj (UniversalEnvelopingAlgebra.ι ℂ x)) =
      UniversalEnvelopingAlgebra.ι ℂ x
    rw [envelopingConj_ι, envelopingConj_ι, complexLieConj_complexLieConj]
  exact congrArg (fun φ : D.EnvelopingAlgebra →ₐ[ℂ] D.EnvelopingAlgebra => φ u) h

omit [IsScalarTower E K A] in
theorem envelopingConj_bijective : Function.Bijective D.envelopingConj :=
  Function.Involutive.bijective D.envelopingConj_envelopingConj

omit [IsScalarTower E K A] in
/-- Complex conjugation preserves the centre `Z(𝔤_ℂ)`. -/
theorem envelopingConj_mem_center {z : D.EnvelopingAlgebra} (hz : z ∈ D.EnvelopingCenter) :
    D.envelopingConj z ∈ D.EnvelopingCenter := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro a
  obtain ⟨b, rfl⟩ := D.envelopingConj_bijective.2 a
  rw [← _root_.map_mul, ← _root_.map_mul, hz b]

/-- **Complex conjugation of the centre `Z(𝔤_ℂ)`.** -/
def centerConj (z : D.EnvelopingCenter) : D.EnvelopingCenter :=
  ⟨D.envelopingConj z, D.envelopingConj_mem_center z.2⟩

omit [IsScalarTower E K A] in
@[simp] theorem coe_centerConj (z : D.EnvelopingCenter) :
    (D.centerConj z : D.EnvelopingAlgebra) = D.envelopingConj z :=
  rfl

omit [IsScalarTower E K A] in
theorem centerConj_centerConj (z : D.EnvelopingCenter) : D.centerConj (D.centerConj z) = z :=
  Subtype.ext (D.envelopingConj_envelopingConj z)

omit [IsScalarTower E K A] in
theorem centerConj_surjective : Function.Surjective D.centerConj :=
  fun z => ⟨D.centerConj z, D.centerConj_centerConj z⟩

/-! ### Complex conjugation of smooth functions -/

omit [IsScalarTower E K A] in
/-- The complex conjugate of a smooth function on `GG(ℝ)` is smooth. -/
theorem isSmoothReal_conj {f : D.rationalInvolution.Points ℝ → ℂ}
    (hf : D.rationalInvolution.IsSmoothReal f) :
    D.rationalInvolution.IsSmoothReal fun g => conj (f g) := by
  intro d c g₀
  obtain ⟨Ω, F, hΩ, hg₀, hF, hfF⟩ := hf d c g₀
  refine ⟨Ω, fun y => conj (F y), hΩ, hg₀,
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hF, fun g hg => ?_⟩
  change conj (f g) = conj (F (c g.realElement))
  rw [hfF g hg]

/-- **Pointwise complex conjugation of smooth functions**, `φ ↦ φ̄`, a conjugate-linear map. -/
def smoothConj : D.smoothFunctions →ₛₗ[starRingEnd ℂ] D.smoothFunctions where
  toFun φ := ⟨fun p => conj ((φ : D.AdelicPoints → ℂ) p), fun y => D.isSmoothReal_conj (φ.2 y)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (starRingEnd ℂ) _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => _root_.map_mul (starRingEnd ℂ) _ _)

omit [IsScalarTower E K A] in
@[simp] theorem smoothConj_apply_coe (φ : D.smoothFunctions) (p : D.AdelicPoints) :
    (D.smoothConj φ : D.AdelicPoints → ℂ) p = conj ((φ : D.AdelicPoints → ℂ) p) :=
  rfl

omit [IsScalarTower E K A] in
theorem smoothConj_smoothConj (φ : D.smoothFunctions) : D.smoothConj (D.smoothConj φ) = φ :=
  Subtype.ext (funext fun _ => Complex.conj_conj _)

omit [IsScalarTower E K A] in
theorem smoothConj_realTranslation (k : D.rationalInvolution.Points ℝ) (φ : D.smoothFunctions) :
    D.smoothConj (D.realTranslation k φ) = D.realTranslation k (D.smoothConj φ) := by
  apply Subtype.ext
  funext p
  simp only [smoothConj_apply_coe, realTranslation_apply_coe]

omit [IsScalarTower E K A] in
theorem smoothConj_finiteTranslation (h : D.rationalInvolution.FiniteAdelicPoints)
    (φ : D.smoothFunctions) :
    D.smoothConj (D.finiteTranslation h φ) = D.finiteTranslation h (D.smoothConj φ) := by
  apply Subtype.ext
  funext p
  simp only [smoothConj_apply_coe, finiteTranslation_apply_coe]

/-- Right derivatives along `X ∈ 𝔤` commute with complex conjugation. -/
theorem smoothConj_smoothDerivative (X : D.realLieAlgebra) (φ : D.smoothFunctions) :
    D.smoothConj (D.smoothDerivative C X φ) = D.smoothDerivative C X (D.smoothConj φ) := by
  apply Subtype.ext
  funext p
  rw [smoothConj_apply_coe, smoothDerivative_apply_coe, smoothDerivative_apply_coe]
  simp only [rightDerivative, smoothConj_apply_coe, starRingEnd_apply]
  exact (deriv.star).symm

/-- **`R(x) φ̄ = conj(R(x̄) φ)`**, written as `conj(R(x) φ) = R(x̄) φ̄`, for `x ∈ 𝔤_ℂ`. -/
theorem smoothConj_smoothLie (x : D.complexLieAlgebra) (φ : D.smoothFunctions) :
    D.smoothConj (D.smoothLie C x φ) = D.smoothLie C (D.complexLieConj x) (D.smoothConj φ) := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [smoothLie_tmul, complexLieConj_tmul, smoothLie_tmul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smulₛₗ, smoothConj_smoothDerivative]
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, map_add, LinearMap.add_apply]

/-- Conjugation of an operator on smooth functions by `φ ↦ φ̄`. -/
def conjEnd (T : Module.End ℂ D.smoothFunctions) : Module.End ℂ D.smoothFunctions :=
  (D.smoothConj.comp T).comp D.smoothConj

omit [IsScalarTower E K A] in
@[simp] theorem conjEnd_apply (T : Module.End ℂ D.smoothFunctions) (φ : D.smoothFunctions) :
    D.conjEnd T φ = D.smoothConj (T (D.smoothConj φ)) :=
  rfl

theorem conjEnd_smoothLie (x : D.complexLieAlgebra) :
    D.conjEnd (D.smoothLie C x) = D.smoothLie C (D.complexLieConj x) := by
  apply LinearMap.ext
  intro φ
  rw [conjEnd_apply, smoothConj_smoothLie, smoothConj_smoothConj]

/-- **The action of `U(𝔤_ℂ)` intertwines complex conjugation**: `u φ̄ = conj(ū φ)` in the form
`U(ū) = conj ∘ U(u) ∘ conj`. -/
theorem envelopingAction_envelopingConj (u : D.EnvelopingAlgebra) :
    D.envelopingAction C (D.envelopingConj u) = D.conjEnd (D.envelopingAction C u) := by
  let Ψ : D.EnvelopingAlgebra →ₐ[ℂ] Module.End ℂ D.smoothFunctions :=
    { toFun := fun v => D.conjEnd (D.envelopingAction C (D.envelopingConj v))
      map_one' := by
        apply LinearMap.ext
        intro φ
        simp only [_root_.map_one, conjEnd_apply, Module.End.one_apply, smoothConj_smoothConj]
      map_mul' := fun v w => by
        apply LinearMap.ext
        intro φ
        simp only [_root_.map_mul, conjEnd_apply, Module.End.mul_apply, smoothConj_smoothConj]
      map_zero' := by
        apply LinearMap.ext
        intro φ
        simp only [map_zero, conjEnd_apply, LinearMap.zero_apply]
      map_add' := fun v w => by
        apply LinearMap.ext
        intro φ
        simp only [map_add, conjEnd_apply, LinearMap.add_apply]
      commutes' := fun c => by
        apply LinearMap.ext
        intro φ
        simp only [envelopingConj_algebraMap, AlgHom.commutes, conjEnd_apply,
          Module.algebraMap_end_apply, LinearMap.map_smulₛₗ, smoothConj_smoothConj,
          Complex.conj_conj] }
  have hΨ : Ψ = D.envelopingAction C := by
    refine (UniversalEnvelopingAlgebra.lift_unique ℂ (D.smoothLie C) Ψ).mp ?_
    funext x
    change D.conjEnd (D.envelopingAction C (D.envelopingConj (UniversalEnvelopingAlgebra.ι ℂ x))) =
      D.smoothLie C x
    rw [envelopingConj_ι, envelopingAction_ι, conjEnd_smoothLie, complexLieConj_complexLieConj]
  have h := congrArg (fun φ : D.EnvelopingAlgebra →ₐ[ℂ] Module.End ℂ D.smoothFunctions =>
    φ (D.envelopingConj u)) hΨ
  change D.conjEnd (D.envelopingAction C (D.envelopingConj (D.envelopingConj u))) =
    D.envelopingAction C (D.envelopingConj u) at h
  rw [envelopingConj_envelopingConj] at h
  exact h.symm

theorem smoothConj_envelopingAction (u : D.EnvelopingAlgebra) (φ : D.smoothFunctions) :
    D.smoothConj (D.envelopingAction C u φ) =
      D.envelopingAction C (D.envelopingConj u) (D.smoothConj φ) := by
  rw [envelopingAction_envelopingConj, conjEnd_apply, smoothConj_smoothConj]

theorem smoothConj_centerAction (z : D.EnvelopingCenter) (φ : D.smoothFunctions) :
    D.smoothConj (D.centerAction C z φ) = D.centerAction C (D.centerConj z) (D.smoothConj φ) :=
  D.smoothConj_envelopingAction C (z : D.EnvelopingAlgebra) φ

/-! ### Complex conjugation of automorphic forms -/

/-- **The complex conjugate of an automorphic form is automorphic**: `φ̄` is left
`GG(ℚ)`-invariant and right invariant under the same compact open subgroup as `φ`, its
`K_∞`-translates are the conjugates of those of `φ`, and its `Z(𝔤_ℂ)`-translates are the
conjugates of those of `φ` by `centerConj`. -/
theorem smoothConj_mem_smoothAutomorphicForms {φ : D.smoothFunctions}
    (hφ : φ ∈ D.smoothAutomorphicForms C) : D.smoothConj φ ∈ D.smoothAutomorphicForms C := by
  rw [mem_smoothAutomorphicForms_iff] at hφ ⊢
  obtain ⟨ha, ⟨L, hb⟩, hc, hd⟩ := hφ
  refine ⟨fun γ p => ?_, ⟨L, fun u hu p => ?_⟩, ?_, ?_⟩
  · rw [smoothConj_apply_coe, smoothConj_apply_coe, ha γ p]
  · rw [smoothConj_apply_coe, smoothConj_apply_coe, hb u hu p]
  · exact IsFiniteVector.map_conj D.smoothConj (ρ := D.archimedeanTranslation C)
      (τ := D.archimedeanTranslation C) (α := id) Function.surjective_id
      (fun k ψ => D.smoothConj_realTranslation (k : D.rationalInvolution.Points ℝ) ψ) hc
  · exact IsFiniteVector.map_conj D.smoothConj (ρ := (D.centerAction C).toMonoidHom)
      (τ := (D.centerAction C).toMonoidHom) (α := D.centerConj) D.centerConj_surjective
      (fun z ψ => D.smoothConj_centerAction C z ψ) hd

/-- **Complex conjugation of automorphic forms**, `φ ↦ φ̄`, a conjugate-linear map. -/
def automorphicConj : D.automorphicForms C →ₛₗ[starRingEnd ℂ] D.automorphicForms C where
  toFun φ := ⟨(D.smoothConj (D.automorphicToSmooth C φ) : D.AdelicPoints → ℂ),
    D.coe_mem_automorphicForms C
      (D.smoothConj_mem_smoothAutomorphicForms C (D.automorphicToSmooth_mem C φ))⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (starRingEnd ℂ) _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => _root_.map_mul (starRingEnd ℂ) _ _)

@[simp] theorem automorphicToSmooth_automorphicConj (φ : D.automorphicForms C) :
    D.automorphicToSmooth C (D.automorphicConj C φ) = D.smoothConj (D.automorphicToSmooth C φ) :=
  rfl

theorem automorphicConj_automorphicConj (φ : D.automorphicForms C) :
    D.automorphicConj C (D.automorphicConj C φ) = φ := by
  apply D.automorphicToSmooth_injective C
  rw [automorphicToSmooth_automorphicConj, automorphicToSmooth_automorphicConj,
    smoothConj_smoothConj]

/-- Complex conjugation of automorphic forms as a conjugate-linear bijection. -/
def automorphicConjEquiv : D.automorphicForms C ≃ₛₗ[starRingEnd ℂ] D.automorphicForms C :=
  { D.automorphicConj C with
    invFun := D.automorphicConj C
    left_inv := D.automorphicConj_automorphicConj C
    right_inv := D.automorphicConj_automorphicConj C }

@[simp] theorem automorphicConjEquiv_apply (φ : D.automorphicForms C) :
    D.automorphicConjEquiv C φ = D.automorphicConj C φ :=
  rfl

/-- Complex conjugation commutes with right translation by `K_∞`. -/
theorem automorphicConj_automorphicKAction (k : D.archimedeanCentralizer C)
    (φ : D.automorphicForms C) :
    D.automorphicConj C (D.automorphicKAction C k φ) =
      D.automorphicKAction C k (D.automorphicConj C φ) := by
  apply D.automorphicToSmooth_injective C
  rw [automorphicToSmooth_automorphicConj, automorphicToSmooth_automorphicKAction,
    automorphicToSmooth_automorphicKAction, automorphicToSmooth_automorphicConj,
    smoothConj_realTranslation]

/-- Complex conjugation commutes with right translation by `GG(𝔸_f)`. -/
theorem automorphicConj_automorphicFiniteAction (h : D.rationalInvolution.FiniteAdelicPoints)
    (φ : D.automorphicForms C) :
    D.automorphicConj C (D.automorphicFiniteAction C h φ) =
      D.automorphicFiniteAction C h (D.automorphicConj C φ) := by
  apply D.automorphicToSmooth_injective C
  rw [automorphicToSmooth_automorphicConj, automorphicToSmooth_automorphicFiniteAction,
    automorphicToSmooth_automorphicFiniteAction, automorphicToSmooth_automorphicConj,
    smoothConj_finiteTranslation]

/-- Complex conjugation carries `R(x)` to `R(x̄)` on automorphic forms. -/
theorem automorphicConj_automorphicLie (x : D.complexLieAlgebra) (φ : D.automorphicForms C) :
    D.automorphicConj C (D.automorphicLie C x φ) =
      D.automorphicLie C (D.complexLieConj x) (D.automorphicConj C φ) := by
  apply D.automorphicToSmooth_injective C
  rw [automorphicToSmooth_automorphicConj, automorphicToSmooth_automorphicLie,
    automorphicToSmooth_automorphicLie, automorphicToSmooth_automorphicConj,
    smoothConj_smoothLie]

end CentralSimpleUnitaryData

end Langlands.Shimura
