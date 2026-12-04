import Langlands.Representation.Classification.LocalFieldUnitaryGenericStatement
import Langlands.Representation.Classification.UnitaryGenericExhaustionProof
import Langlands.LocalField.PadicRealization
import Langlands.JacquetLanglands.PadicSquareIntegrabilityComparison
import Langlands.AllField.Representation.Induction.BlockEquivalence
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Whittaker.Transport

/-!
# Generic unitary representations of `GL_n` over a local field given by instances

Proof of `LocalFieldUnitaryGenericExhaustionStatement` from the `PadicField` form
`unitaryGenericExhaustion`, through the realization of a characteristic-zero local field as a
`PadicField` on its own carrier (`LocalFieldData.toPadicField`). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Classification

open Langlands.GeneralLinear Langlands.JacquetLanglands HarmonicAnalysis _root_.CategoryTheory

universe u uV uW

section Reindex

variable {K : Type u} [Field K]

/-- Reindexing along `finCongr` of a reflexive equality is the identity. -/
theorem reindex_finCongr_self {m : ℕ} (h : m = m) (g : GeneralLinear m K) :
    GeneralLinear.reindex (R := K) (finCongr h) g = g :=
  Units.ext (Matrix.ext fun _ _ => rfl)

/-- A representation pulled back along `finCongr` of a reflexive equality is the original one. -/
theorem comp_reindex_finCongr_self {m : ℕ} (h : m = m) {V : Type uV} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (GeneralLinear m K) V) :
    ρ.comp (GeneralLinear.reindex (R := K) (finCongr h)).toMonoidHom = ρ :=
  MonoidHom.ext fun g => congrArg ρ (reindex_finCongr_self h g)

end Reindex

section Hermitian

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

/-- An isomorphism `h ▸ A ≅ A'` of smooth representations along an equality of ranks gives an
equivalence between `A'` pulled back along `finCongr h` and `A`. -/
theorem nonempty_equiv_comp_reindex_of_iso {m m' : ℕ} (h : m = m')
    (A : letI := T.topology; SmoothRep.{0, u, uV} ℂ (GeneralLinear m F.Carrier))
    (A' : letI := T.topology; SmoothRep.{0, u, uV} ℂ (GeneralLinear m' F.Carrier)) :
    letI := T.topology
    Nonempty ((h ▸ A) ≅ A') →
      Nonempty (Representation.Equiv
        (A'.representation.comp
          (GeneralLinear.reindex (R := F.Carrier) (finCongr h)).toMonoidHom)
        A.representation) := by
  let := T.topology
  subst h
  rintro ⟨i⟩
  rw [comp_reindex_finCongr_self]
  exact ⟨SmoothRep.equivOfIso i.symm⟩

/-- Hermitian symmetry of a `PadicField` parameter family, in the sense of
`HasHermitianSymmetricParameters`, gives `HasHermitianSymmetricExponents` for the underlying
representations. -/
theorem hasHermitianSymmetricExponents_of_parameters {n : ℕ} (B : BlockShape n)
    (δ : letI := T.topology
      ∀ i, SmoothRep.{0, u, max u uV} ℂ (GeneralLinear (B.size i) F.Carrier))
    (s : Fin B.length → ℝ) (h : HasHermitianSymmetricParameters.{u, uV} F T B δ s) :
    letI := T.topology
    HasHermitianSymmetricExponents B (fun a => (δ a).representation) s := by
  let := T.topology
  obtain ⟨e, hsize, H⟩ := h
  refine ⟨e, fun a => ⟨?_, hsize a, ?_⟩⟩
  · have h1 := (H a).1
    simp only at h1
    linarith
  · exact nonempty_equiv_comp_reindex_of_iso T (hsize a) (δ a) (δ (e a)) (H a).2

end Hermitian

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

/-- With the instances of a `PadicField` topological datum, square-integrability modulo the
center in the instance form agrees with the `PadicField` form. -/
theorem isSquareIntegrable_iff_padicField {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F.Carrier) V) :
    let := T.topology
    let := T.valuativeRel
    have := T.localField
    IsSquareIntegrable π ↔ T.IsSquareIntegrable π := by
  intro _ _ _
  rfl

/-- The `PadicField` normalized product induction and the `LocalFieldData` normalized product
induction of the underlying datum are equivalent: both are the normalized induction for
definitionally equal half-modulus characters of the Levi subgroup. -/
theorem nonempty_equiv_toLocalFieldData_normalizedProductInduced {n : ℕ} (B : BlockShape n)
    {V : Fin B.length → Type uV} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (σ : ∀ a, Representation ℂ (GeneralLinear (B.size a) F.Carrier) (V a)) :
    Nonempty ((T.normalizedProductInduced B σ).Equiv
      (T.toLocalFieldData.normalizedProductInduced B σ)) := by
  let := T.topology
  have hRing : @IsTopologicalRing F.Carrier T.topology _ := by
    let := T.valuativeRel
    have := T.localField
    infer_instance
  have key : ∀ χ χ' : Induction.SmoothCharacter ℂ (B.Levi F.Carrier), χ = χ' →
      Nonempty ((@BlockShape.normalizedInducedOf F.Carrier _ T.topology hRing _ B _ _ _ χ
          (B.blockTensor σ)).Equiv
        (@BlockShape.normalizedInducedOf F.Carrier _ T.topology hRing _ B _ _ _ χ'
          (B.blockTensor σ))) := by
    rintro χ _ rfl
    exact ⟨Representation.Equiv.refl _⟩
  unfold PadicField.TopologicalData.normalizedProductInduced
    PadicField.TopologicalData.normalizedParabolicInduced
  unfold LocalFieldData.normalizedProductInduced LocalFieldData.normalizedParabolicInduced
  exact key (T.leviHalfCharacter B) (T.toLocalFieldData.leviHalfCharacter B) rfl

/-- The twisted blocks `ν^{s_a} δ_a` of a `PadicField` datum are the instance-form twists
`realPowerTwist (determinantNorm F (B.size a)) (s a) δ_a`. -/
theorem twistedBlocks_representation_eq {n : ℕ} (B : BlockShape n)
    (δ : letI := T.topology
      ∀ i, SmoothRep.{0, u, uV} ℂ (GeneralLinear (B.size i) F.Carrier))
    (s : Fin B.length → ℝ) (a : Fin B.length) :
    let := T.topology
    let := T.valuativeRel
    have := T.localField
    (T.twistedBlocks B δ s a).representation =
      realPowerTwist (determinantNorm F.Carrier (B.size a)) (s a) (δ a).representation := by
  intro _ _ _
  have h : determinantNorm F.Carrier (B.size a) = T.determinantNorm (B.size a) :=
    determinantNorm_eq_padic T (B.size a)
  rw [h]
  rfl

/-- The class-form exhaustion over the carrier of a `PadicField`, with the instances of its
topological datum, deduced from the `PadicField` form `unitaryGenericExhaustion`. -/
theorem padicField_unitaryGenericExhaustion_instanceForm (r : ℕ) {W : Type uW}
    [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W)
    (hU : IsUnitarizable τ) :
    let := T.topology
    let := T.valuativeRel
    have := T.localField
    ∀ ψ : UnitaryAdditiveCharacter F.Carrier, Whittaker.IsGeneric ψ r τ →
    ∃ (B : BlockShape (r + 1)) (X : Fin B.length → Type (max u uW))
      (_ : ∀ a, AddCommGroup (X a)) (_ : ∀ a, Module ℂ (X a))
      (η : ∀ a, Representation ℂ (GeneralLinear (B.size a) F.Carrier) (X a))
      (s : Fin B.length → ℝ),
      (∀ a, (η a).IsIrreducible ∧ IsSquareIntegrable (η a)) ∧
      (∀ a, |s a| < 1 / 2) ∧
      HasHermitianSymmetricExponents B η s ∧
      Nonempty (Representation.Equiv τ (T.toLocalFieldData.normalizedProductInduced B
        (fun a => realPowerTwist (determinantNorm F.Carrier (B.size a)) (s a) (η a)))) := by
  intro _ _ _ ψ hg
  let π : SmoothRep.{0, u, max u uW} ℂ (GeneralLinear (r + 1) F.Carrier) :=
    SmoothRep.of (universeLiftRepresentation.{u} τ)
      ((isSmooth_universeLift_iff τ).mpr hg.2.1.1)
  have hπg : Whittaker.IsGeneric ψ r π.representation :=
    (Whittaker.isGeneric_iff_of_equiv ψ r (universeLiftEquiv.{u} τ)).mp hg
  have hπu : IsUnitarizable π.representation :=
    ⟨hU.some.ofEquiv (universeLiftEquiv.{u} τ).symm⟩
  obtain ⟨B, δ, s, ⟨hδ, hs, hherm⟩, ⟨iso⟩⟩ :=
    unitaryGenericExhaustion.{u, uW} F T r ψ π hπg hπu
  refine ⟨B, fun a => δ a, fun a => inferInstance, fun a => inferInstance,
    fun a => (δ a).representation, s,
    fun a => ⟨(hδ a).1, (isSquareIntegrable_iff_padicField T _).mpr (hδ a).2.2⟩,
    fun a => abs_lt.mpr (hs a), hasHermitianSymmetricExponents_of_parameters T B δ s hherm, ?_⟩
  have E : τ.Equiv (T.normalizedProductInduced B
      (fun a => (T.twistedBlocks B δ s a).representation)) :=
    (universeLiftEquiv.{u} τ).trans (SmoothRep.equivOfIso iso)
  obtain ⟨E₂⟩ := nonempty_equiv_toLocalFieldData_normalizedProductInduced T B
    (fun a => (T.twistedBlocks B δ s a).representation)
  exact ⟨(E.trans E₂).trans (T.toLocalFieldData.normalizedProductInducedEquiv B fun a =>
    equivOfRepresentationEq (twistedBlocks_representation_eq T B δ s a))⟩

end Padic

/-- **Exhaustion of generic unitary representations over a local field given by instances.**
Every unitarizable generic representation of `GL_n(K)`, `K` a nonarchimedean local field of
characteristic zero, is isomorphic to `η₁ν^{s₁} × ⋯ × η_rν^{s_r}` with irreducible
square-integrable `η_a`, `|s_a| < 1/2` and `(η_a, s_a)` stable under `(η, s) ↦ (η, -s)`. -/
theorem localFieldUnitaryGenericExhaustion :
    LocalFieldUnitaryGenericExhaustionStatement.{u, uW} := by
  intro K _ _ _ _ _ n W _ _ τ hU hgen
  obtain ⟨r, hr, ψ, hg⟩ := hgen
  subst hr
  rw [comp_reindex_finCongr_self] at hg
  let L := LocalFieldData.ofInstances K
  let p := ringChar L.ResidueField
  have : Fact p.Prime := ⟨L.residueCharacteristic_prime⟩
  have : CharP L.ResidueField p := ⟨ringChar.spec L.ResidueField⟩
  exact padicField_unitaryGenericExhaustion_instanceForm (L.toPadicTopologicalData p) r τ hU ψ hg

end Langlands.Classification
