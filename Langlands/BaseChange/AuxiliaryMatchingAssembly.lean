import Langlands.TraceFormula.RigidOrbitalIntegral
import Langlands.BaseChange.CyclicInductionTransfer

/-!
# Matching orbital integrals from rigid conjugacy

Abstract form of the matching computation of this construction, which follows Henniart–Herb,
Appendix A.2–A.3 (printed pp. 186–189). The function on `H` displayed in A.2 carries one cutoff,
on the union of the Galois windows. The function used here is a sum of Galois translates
`f₁ ∘ τ`, where `f₁` is cut off by the window `ι⁻¹(S)` and `f₁ ∘ τ` by its translate
`τ⁻¹(ι⁻¹(S))`. The sum is normalized by `r = baseSet.card`. By `card_classSet`, `r` is the
number of Galois elements `τ` whose window the `H`-conjugacy class meets, for every class that
meets at least one window. A class disjoint from all the windows meets none of them, and no
summand contributes to its orbital integral. Rigidity is a hypothesis here. The
Library verifies it for the scalar-congruence window `ζ Fˣ K_a` (`rigid_supportSet`), not for
the set `ζ U_{E'} K_a` printed in A.2. For that set, Lemma 2 of A.2 fails when `n ≥ 2`, as the
Frobenius automorphism of `E'/F` shows (see the paired Markdown page).

Let `ι : H = GL_m(E) → G = GL_{md}(F)` be the restriction embedding of a basis. Suppose given a set `S ⊆ G` and a compact open subgroup `J` of `G` such that

* conjugation by `J` preserves `S`;
* every `g` with `g⁻¹ s g ∈ S` for some `s ∈ S` lies in `Fˣ J` (rigidity);
* a regular element of `H` whose image is `G`-conjugate into `S` has a Galois conjugate of an
  `H`-conjugate whose image lies in `S` (a form of Lemma 1 of Henniart–Herb, A.2);
* matrices `s_τ ∈ G` satisfy `ι(τ x) = s_τ ι(x) s_τ⁻¹` for the entrywise Galois action;
* `κ ∘ det` is trivial on `J`, on `ι(H)` and at every `s_τ`.

For a function `φ` on `G` supported in `S` and invariant under conjugation by `J`, put
`f₁ = A · Δ · (φ ∘ ι)` and `f = ∑_τ μ_H(K_τ)⁻¹ · f₁ ∘ τ` with `K_τ = {h | ι(τ h) ∈ J}`.
The module computes the ordinary orbital integrals of `f` and the `κ`-orbital integrals of
`φ` by `orbitalIntegral_eq_of_rigid` and `weightedOrbitalIntegral_eq_of_rigid`, and shows that
they match for `A = μ_G(J) / r`, where `r` is the number of Galois elements `τ` with
`ι(w) s_τ⁻¹ ∈ Fˣ J` for some `w ∈ H`.
-/

noncomputable section

set_option linter.overlappingInstances false

namespace Langlands.BaseChange

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

section Scalars

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d : ℕ}

/-- The scalar matrices of `Fˣ` in `GL_m(E)`. -/
abbrev fieldScalar (m : ℕ) : Fˣ →* GeneralLinear m E :=
  GeneralLinear.scalar.comp (Units.map (algebraMap F E).toMonoidHom)

theorem fieldScalar_val (m : ℕ) (z : Fˣ) :
    ((fieldScalar (E := E) m z : GeneralLinear m E) : Matrix (Fin m) (Fin m) E) =
      algebraMap F (Matrix (Fin m) (Fin m) E) (z : F) := by
  ext i j
  simp [fieldScalar, Matrix.algebraMap_matrix_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply]

/-- The restriction embedding sends the scalar matrices of `Fˣ` in `GL_m(E)` to the scalar
matrices of `GL_{md}(F)`. -/
theorem restrictionEmbedding_fieldScalar (b : Module.Basis (Fin d) F E) (m : ℕ) (z : Fˣ) :
    restrictionEmbedding b m (fieldScalar m z) = GeneralLinear.scalar z := by
  apply Units.ext
  rw [restrictionEmbedding_val, fieldScalar_val, AlgHom.commutes]
  ext i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- The entrywise Galois action fixes the scalar matrices of `Fˣ`. -/
theorem entrywiseAut_fieldScalar (τ : E ≃ₐ[F] E) (m : ℕ) (z : Fˣ) :
    entrywiseAut τ m (fieldScalar m z) = fieldScalar m z := by
  apply Units.ext
  ext i j
  rw [entrywiseAut_apply_apply]
  change τ (((fieldScalar (E := E) m z : GeneralLinear m E) :
    Matrix (Fin m) (Fin m) E) i j) = _
  rw [fieldScalar_val]
  simp only [Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp

theorem fieldScalar_mem_glCentralizer (m : ℕ) (z : Fˣ) (γ : GeneralLinear m E) :
    fieldScalar m z ∈ glCentralizer γ := by
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  exact Matrix.GeneralLinearGroup.scalar_commute _ γ

theorem glScalar_mem_glCentralizer {n : ℕ} (z : Fˣ) (γ : GeneralLinear n F) :
    GeneralLinear.scalar z ∈ glCentralizer γ := by
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  exact Matrix.GeneralLinearGroup.scalar_commute _ γ

end Scalars

section Input

variable {F : Type u} [Field F] [TopologicalSpace F]
variable {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] {d : ℕ}

/-- The group-theoretic input of the auxiliary matching construction: a support `S` in
`GL_{md}(F)`, a compact open subgroup `J` controlling conjugation into `S`, and matrices
`galoisMatrix τ` realizing the entrywise Galois action on the image of `GL_m(E)`. -/
structure AuxiliaryMatchingInput (m : ℕ) (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) where
  /-- The support of the test on `GL_{md}(F)`. -/
  S : Set (GeneralLinear (m * d) F)
  /-- The compact open subgroup controlling conjugation into `S`. -/
  J : OpenSubgroup (GeneralLinear (m * d) F)
  isCompact_J : IsCompact (J : Set (GeneralLinear (m * d) F))
  /-- Matrices realizing the Galois action on the image of `GL_m(E)`. -/
  galoisMatrix : (E ≃ₐ[F] E) → GeneralLinear (m * d) F
  restriction_entrywiseAut : ∀ τ x, restrictionEmbedding b m (entrywiseAut τ m x) =
    galoisMatrix τ * restrictionEmbedding b m x * (galoisMatrix τ)⁻¹
  kappa_galoisMatrix : ∀ τ, κ (GeneralLinear.determinant (galoisMatrix τ)) = 1
  kappa_restriction : ∀ h, κ (GeneralLinear.determinant (restrictionEmbedding b m h)) = 1
  kappa_J : ∀ k ∈ J, κ (GeneralLinear.determinant k) = 1
  rigid : ∀ x ∈ S, ∀ g, g⁻¹ * x * g ∈ S → ∃ z : Fˣ, ∃ k ∈ J, g = GeneralLinear.scalar z * k
  conj_mem : ∀ x ∈ S, ∀ k ∈ J, k⁻¹ * x * k ∈ S
  continuous_restriction : Continuous (restrictionEmbedding b m)
  continuous_entrywiseAut : ∀ τ : E ≃ₐ[F] E, Continuous (entrywiseAut τ m)
  isCompact_preimage : ∀ τ : E ≃ₐ[F] E,
    IsCompact {h | restrictionEmbedding b m (entrywiseAut τ m h) ∈ J}

namespace AuxiliaryMatchingInput

variable {m : ℕ} {b : Module.Basis (Fin d) F E} {κ : Fˣ →* Circle}
variable (D : AuxiliaryMatchingInput m b κ)

local notation "ι" => restrictionEmbedding b m

/-- The compact open subgroup `K_τ = {h | ι(τ h) ∈ J}` of `GL_m(E)`. -/
def galoisSubgroup (τ : E ≃ₐ[F] E) : OpenSubgroup (GeneralLinear m E) where
  toSubgroup := D.J.toSubgroup.comap ((restrictionEmbedding b m).comp
    (entrywiseAut τ m).toMonoidHom)
  isOpen' := D.J.isOpen.preimage (D.continuous_restriction.comp (D.continuous_entrywiseAut τ))

theorem mem_galoisSubgroup (τ : E ≃ₐ[F] E) (h : GeneralLinear m E) :
    h ∈ D.galoisSubgroup τ ↔ ι (entrywiseAut τ m h) ∈ D.J :=
  Iff.rfl

theorem isCompact_galoisSubgroup (τ : E ≃ₐ[F] E) :
    IsCompact (D.galoisSubgroup τ : Set (GeneralLinear m E)) :=
  D.isCompact_preimage τ

/-- Conjugation of the image of `τ(y⁻¹ γ y)` in terms of `x = ι(y) s_τ⁻¹`. -/
theorem restriction_entrywiseAut_conj (τ : E ≃ₐ[F] E) (y γ : GeneralLinear m E) :
    ι (entrywiseAut τ m (y⁻¹ * γ * y)) =
      (ι y * (D.galoisMatrix τ)⁻¹)⁻¹ * ι γ * (ι y * (D.galoisMatrix τ)⁻¹) := by
  rw [D.restriction_entrywiseAut, map_mul, map_mul, map_inv]
  group

/-- For `s ∈ S`, a conjugate `g⁻¹ s g` lies in `S` exactly when `g ∈ Fˣ J`. -/
theorem conj_mem_iff {x : GeneralLinear (m * d) F} (hx : x ∈ D.S)
    (g : GeneralLinear (m * d) F) :
    g⁻¹ * x * g ∈ D.S ↔ ∃ z : Fˣ, ∃ k ∈ D.J, g = GeneralLinear.scalar z * k := by
  refine ⟨D.rigid x hx g, ?_⟩
  rintro ⟨z, k, hk, rfl⟩
  have hc : (GeneralLinear.scalar z * k)⁻¹ * x * (GeneralLinear.scalar z * k) =
      k⁻¹ * x * k := by
    have hz : GeneralLinear.scalar z * x = x * GeneralLinear.scalar z :=
      Matrix.GeneralLinearGroup.scalar_commute z x
    calc (GeneralLinear.scalar z * k)⁻¹ * x * (GeneralLinear.scalar z * k)
        = k⁻¹ * ((GeneralLinear.scalar z)⁻¹ * (x * GeneralLinear.scalar z)) * k := by group
      _ = k⁻¹ * x * k := by rw [← hz]; group
  rw [hc]
  exact D.conj_mem x hx k hk

variable [Fintype (E ≃ₐ[F] E)]

open Classical in
/-- The Galois elements `τ` for which some `τ(y⁻¹ γ y)` has image in `S`. -/
def classSet (γ : GeneralLinear m E) : Finset (E ≃ₐ[F] E) :=
  Finset.univ.filter fun τ => ∃ y : GeneralLinear m E, ι (entrywiseAut τ m (y⁻¹ * γ * y)) ∈ D.S

open Classical in
/-- The Galois elements `τ` with `ι(w) s_τ⁻¹ ∈ Fˣ J` for some `w`. -/
def baseSet : Finset (E ≃ₐ[F] E) :=
  Finset.univ.filter fun τ => ∃ w : GeneralLinear m E, ∃ z : Fˣ, ∃ k ∈ D.J,
    ι w * (D.galoisMatrix τ)⁻¹ = GeneralLinear.scalar z * k

theorem mem_classSet (γ : GeneralLinear m E) (τ : E ≃ₐ[F] E) :
    τ ∈ D.classSet γ ↔ ∃ y : GeneralLinear m E, ι (entrywiseAut τ m (y⁻¹ * γ * y)) ∈ D.S := by
  classical
  simp [classSet]

theorem mem_baseSet (τ : E ≃ₐ[F] E) :
    τ ∈ D.baseSet ↔ ∃ w : GeneralLinear m E, ∃ z : Fˣ, ∃ k ∈ D.J,
      ι w * (D.galoisMatrix τ)⁻¹ = GeneralLinear.scalar z * k := by
  classical
  simp [baseSet]

/-- At an element whose image lies in `S`, the class set is the base set. -/
theorem classSet_eq_baseSet {γ : GeneralLinear m E} (hγ : ι γ ∈ D.S) :
    D.classSet γ = D.baseSet := by
  ext τ
  rw [mem_classSet, mem_baseSet]
  constructor
  · rintro ⟨y, hy⟩
    rw [D.restriction_entrywiseAut_conj] at hy
    exact ⟨y, (D.conj_mem_iff hγ _).1 hy⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [D.restriction_entrywiseAut_conj]
    exact (D.conj_mem_iff hγ _).2 hw

/-- Translating along a Galois conjugate of an `H`-conjugate translates the class set. -/
theorem mem_classSet_iff_of_conj (γ : GeneralLinear m E) (τ₀ : E ≃ₐ[F] E)
    (h₀ : GeneralLinear m E) (τ : E ≃ₐ[F] E) :
    τ ∈ D.classSet γ ↔ τ * τ₀⁻¹ ∈ D.classSet (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀)) := by
  rw [mem_classSet, mem_classSet]
  have key : ∀ y : GeneralLinear m E,
      entrywiseAut τ m (y⁻¹ * γ * y) =
        entrywiseAut (τ * τ₀⁻¹) m
          ((entrywiseAut τ₀ m (h₀⁻¹ * y))⁻¹ * entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀) *
            entrywiseAut τ₀ m (h₀⁻¹ * y)) := by
    intro y
    rw [← map_inv, ← map_mul, ← map_mul, ← entrywiseAut_mul_apply, inv_mul_cancel_right]
    congr 1
    group
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨entrywiseAut τ₀ m (h₀⁻¹ * y), by rwa [← key]⟩
  · rintro ⟨w, hw⟩
    refine ⟨h₀ * (entrywiseAut τ₀ m).symm w, ?_⟩
    rw [key]
    simpa only [inv_mul_cancel_left, MulEquiv.apply_symm_apply] using hw

/-- The class set has the cardinality of the base set as soon as it meets `S`. -/
theorem card_classSet {γ : GeneralLinear m E} {τ₀ : E ≃ₐ[F] E} {h₀ : GeneralLinear m E}
    (h0 : ι (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀)) ∈ D.S) :
    (D.classSet γ).card = D.baseSet.card := by
  rw [← D.classSet_eq_baseSet h0]
  refine Finset.card_bij (fun τ _ => τ * τ₀⁻¹) (fun τ hτ => ?_) (fun τ _ τ' _ h => ?_)
    (fun σ hσ => ⟨σ * τ₀, ?_, ?_⟩)
  · exact (D.mem_classSet_iff_of_conj γ τ₀ h₀ τ).1 hτ
  · exact mul_right_cancel h
  · rw [D.mem_classSet_iff_of_conj γ τ₀ h₀, mul_inv_cancel_right]
    exact hσ
  · rw [mul_inv_cancel_right]

theorem baseSet_card_pos {γ : GeneralLinear m E} {τ₀ : E ≃ₐ[F] E} {h₀ : GeneralLinear m E}
    (h0 : ι (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀)) ∈ D.S) : 0 < D.baseSet.card := by
  rw [← D.card_classSet h0]
  exact Finset.card_pos.2 ⟨τ₀, (D.mem_classSet γ τ₀).2 ⟨h₀, h0⟩⟩

/-- The Galois-summed test `h ↦ ∑_τ μ_H(K_τ)⁻¹ f₁(τ h)` on `GL_m(E)`. -/
def galoisSum [MeasurableSpace (GeneralLinear m E)] (μH : Measure (GeneralLinear m E))
    (f₁ : GeneralLinear m E → ℂ) : GeneralLinear m E → ℂ :=
  fun h => ∑ τ, ((μH (D.galoisSubgroup τ : Set (GeneralLinear m E))).toReal : ℂ)⁻¹ *
    f₁ (entrywiseAut τ m h)

end AuxiliaryMatchingInput

end Input

section Orbital

variable {F : Type u} [Field F] [TopologicalSpace F]
variable {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] {d m : ℕ}
variable [IsTopologicalGroup (GeneralLinear (m * d) F)] [T2Space (GeneralLinear (m * d) F)]
  [LocallyCompactSpace (GeneralLinear (m * d) F)] [SecondCountableTopology (GeneralLinear (m * d) F)]
variable [IsTopologicalGroup (GeneralLinear m E)] [T2Space (GeneralLinear m E)]
  [LocallyCompactSpace (GeneralLinear m E)] [SecondCountableTopology (GeneralLinear m E)]
variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
variable [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
variable {b : Module.Basis (Fin d) F E} {κ : Fˣ →* Circle} (D : AuxiliaryMatchingInput m b κ)
variable [Fintype (E ≃ₐ[F] E)]

namespace AuxiliaryMatchingInput

local notation "ι" => restrictionEmbedding b m

omit [IsTopologicalGroup (GeneralLinear (m * d) F)] [T2Space (GeneralLinear (m * d) F)]
  [LocallyCompactSpace (GeneralLinear (m * d) F)] [SecondCountableTopology (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)] in
open Classical in
/-- The orbital integral of one Galois summand `f₁ ∘ τ`, with `f₁ = A · Δ · (φ ∘ ι)`. It
vanishes unless `τ` lies in the class set, and then equals `A Δ(γ) φ(ι γ₀) / μ_T(V)` after
multiplication by `μ_H(K_τ)⁻¹`, where `γ₀ = τ₀(h₀⁻¹ γ h₀)` has image in `S` and
`V = {t | ι(τ₀(h₀⁻¹ t h₀)) ∈ J}`. -/
theorem orbitalIntegral_term (γ : GeneralLinear m E) (τ₀ : E ≃ₐ[F] E) (h₀ : GeneralLinear m E)
    (h0 : ι (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀)) ∈ D.S)
    (φ : GeneralLinear (m * d) F → ℂ) (hφS : ∀ g, φ g ≠ 0 → g ∈ D.S)
    (hφJ : ∀ x, ∀ k ∈ D.J, φ (k⁻¹ * x * k) = φ x) (Δ : GeneralLinear m E → ℂ)
    (hΔ : ∀ (τ : E ≃ₐ[F] E) (y : GeneralLinear m E),
      ι (entrywiseAut τ m (y⁻¹ * γ * y)) ∈ D.S → Δ (entrywiseAut τ m (y⁻¹ * γ * y)) = Δ γ)
    (A : ℂ) (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
    (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) μH μT ν) (τ : E ≃ₐ[F] E) :
    Integrable (twistedOrbitFunction (MonoidHom.id (GeneralLinear m E)) γ
        (fun h => A * Δ (entrywiseAut τ m h) * φ (ι (entrywiseAut τ m h)))) ν ∧
      ((μH (D.galoisSubgroup τ : Set (GeneralLinear m E))).toReal : ℂ)⁻¹ *
          orbitalIntegral γ ν
            (fun h => A * Δ (entrywiseAut τ m h) * φ (ι (entrywiseAut τ m h))) =
        if τ ∈ D.classSet γ then
          A * Δ γ * φ (ι (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀))) *
            ((μT {t : glCentralizer γ |
              ι (entrywiseAut τ₀ m (h₀⁻¹ * (t : GeneralLinear m E) * h₀)) ∈ D.J}).toReal : ℂ)⁻¹
        else 0 := by
  classical
  set f' : GeneralLinear m E → ℂ :=
    fun h => A * Δ (entrywiseAut τ m h) * φ (ι (entrywiseAut τ m h)) with hf'
  have hTc : IsClosed ((glCentralizer γ : Subgroup (GeneralLinear m E)) : Set (GeneralLinear m E)) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id γ
  have : LocallyCompactSpace (glCentralizer γ) := hTc.locallyCompactSpace
  have : SecondCountableTopology (glCentralizer γ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : μT.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  set g₁ : GeneralLinear (m * d) F := ι h₀ * (D.galoisMatrix τ₀)⁻¹ with hg₁
  have hγ₀ : g₁⁻¹ * ι γ * g₁ ∈ D.S := by
    rw [hg₁, ← D.restriction_entrywiseAut_conj]
    exact h0
  split_ifs with hτ
  · obtain ⟨y, hy⟩ := (D.mem_classSet γ τ).1 hτ
    set x : GeneralLinear (m * d) F := ι y * (D.galoisMatrix τ)⁻¹ with hx
    have hyS : x⁻¹ * ι γ * x ∈ D.S := by
      rw [hx, ← D.restriction_entrywiseAut_conj]
      exact hy
    -- `x = g₁ z k` with `z` scalar and `k ∈ J`.
    obtain ⟨z, k, hk, hxk⟩ := D.rigid _ hγ₀ (g₁⁻¹ * x) (by
      have e : (g₁⁻¹ * x)⁻¹ * (g₁⁻¹ * ι γ * g₁) * (g₁⁻¹ * x) = x⁻¹ * ι γ * x := by group
      rw [e]
      exact hyS)
    have hxval : x⁻¹ * ι γ * x = k⁻¹ * (g₁⁻¹ * ι γ * g₁) * k := by
      have hx' : x = g₁ * (GeneralLinear.scalar z * k) := by
        rw [← hxk]; group
      have hzc := Matrix.GeneralLinearGroup.scalar_commute z (g₁⁻¹ * ι γ * g₁)
      rw [hx']
      calc (g₁ * (GeneralLinear.scalar z * k))⁻¹ * ι γ * (g₁ * (GeneralLinear.scalar z * k))
          = k⁻¹ * ((GeneralLinear.scalar z)⁻¹ *
              ((GeneralLinear.scalar z) * (g₁⁻¹ * ι γ * g₁))) * k := by
            rw [hzc]; group
        _ = k⁻¹ * (g₁⁻¹ * ι γ * g₁) * k := by group
    -- the support of `f'` and the rigidity hypothesis of `orbitalIntegral_eq_of_rigid`
    have hS' : ∀ δ, f' δ ≠ 0 → δ ∈ {δ : GeneralLinear m E | ι (entrywiseAut τ m δ) ∈ D.S} := by
      intro δ hδ
      by_contra hn
      apply hδ
      rw [hf']
      simp only
      rw [show φ (ι (entrywiseAut τ m δ)) = 0 from by
        by_contra h; exact hn (hφS _ h), mul_zero]
    have hrigid : ∀ w : GeneralLinear m E,
        w⁻¹ * γ * w ∈ {δ : GeneralLinear m E | ι (entrywiseAut τ m δ) ∈ D.S} →
          ∃ t ∈ glCentralizer γ, ∃ k ∈ D.galoisSubgroup τ, w = t * y * k := by
      intro w hw
      have hwS : (ι w * (D.galoisMatrix τ)⁻¹)⁻¹ * ι γ * (ι w * (D.galoisMatrix τ)⁻¹) ∈ D.S := by
        rw [← D.restriction_entrywiseAut_conj]
        exact hw
      obtain ⟨z', k', hk', hzk⟩ := D.rigid _ hyS (x⁻¹ * (ι w * (D.galoisMatrix τ)⁻¹)) (by
        have e : (x⁻¹ * (ι w * (D.galoisMatrix τ)⁻¹))⁻¹ * (x⁻¹ * ι γ * x) *
              (x⁻¹ * (ι w * (D.galoisMatrix τ)⁻¹)) =
            (ι w * (D.galoisMatrix τ)⁻¹)⁻¹ * ι γ * (ι w * (D.galoisMatrix τ)⁻¹) := by group
        rw [e]
        exact hwS)
      have hcomp : x⁻¹ * (ι w * (D.galoisMatrix τ)⁻¹) = ι (entrywiseAut τ m (y⁻¹ * w)) := by
        rw [D.restriction_entrywiseAut, map_mul, map_inv, hx]
        group
      refine ⟨fieldScalar m z', fieldScalar_mem_glCentralizer m z' γ,
        (fieldScalar m z')⁻¹ * (y⁻¹ * w), ?_, ?_⟩
      · rw [mem_galoisSubgroup, map_mul, map_mul, map_inv, entrywiseAut_fieldScalar, map_inv,
          restrictionEmbedding_fieldScalar, ← hcomp, hzk, inv_mul_cancel_left]
        exact hk'
      · have hc : fieldScalar m z' * y = y * fieldScalar m z' :=
          Matrix.GeneralLinearGroup.scalar_commute _ y
        rw [hc]
        group
    have hinv : ∀ k ∈ D.galoisSubgroup τ,
        f' (k⁻¹ * (y⁻¹ * γ * y) * k) = f' (y⁻¹ * γ * y) := by
      intro k hk
      have hk' : ι (entrywiseAut τ m k) ∈ D.J := hk
      have hconj : ι (entrywiseAut τ m (k⁻¹ * (y⁻¹ * γ * y) * k)) =
          (ι (entrywiseAut τ m k))⁻¹ * ι (entrywiseAut τ m (y⁻¹ * γ * y)) *
            ι (entrywiseAut τ m k) := by
        simp only [map_mul, map_inv]
      have hmemS : ι (entrywiseAut τ m (k⁻¹ * (y⁻¹ * γ * y) * k)) ∈ D.S := by
        rw [hconj]
        exact D.conj_mem _ hy _ hk'
      have hrw : k⁻¹ * (y⁻¹ * γ * y) * k = (y * k)⁻¹ * γ * (y * k) := by group
      rw [hf']
      simp only
      rw [hconj, hφJ _ _ hk', hrw, hΔ τ (y * k) (by rw [← hrw]; exact hmemS), hΔ τ y hy]
    obtain ⟨hint, heq⟩ := orbitalIntegral_eq_of_rigid γ μH μT (D.galoisSubgroup τ)
      (D.isCompact_galoisSubgroup τ) f' _ hS' y hrigid hinv ν hν
    refine ⟨hint, ?_⟩
    rw [heq]
    -- the value of `f'` at `y⁻¹ γ y`
    have hval : f' (y⁻¹ * γ * y) = A * Δ γ * φ (ι (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀))) := by
      rw [hf']
      simp only
      rw [hΔ τ y hy, D.restriction_entrywiseAut_conj, ← hx, hxval, hφJ _ _ hk,
        D.restriction_entrywiseAut_conj]
    -- the stabilizer set
    have hset : {t : glCentralizer γ |
          y⁻¹ * (t : GeneralLinear m E) * y ∈ D.galoisSubgroup τ} =
        {t : glCentralizer γ |
          ι (entrywiseAut τ₀ m (h₀⁻¹ * (t : GeneralLinear m E) * h₀)) ∈ D.J} := by
      ext t
      simp only [Set.mem_ofPred_eq, mem_galoisSubgroup]
      have h1 : ι (entrywiseAut τ m (y⁻¹ * (t : GeneralLinear m E) * y)) =
          k⁻¹ * ((GeneralLinear.scalar z)⁻¹ *
            (ι (entrywiseAut τ₀ m (h₀⁻¹ * (t : GeneralLinear m E) * h₀)) *
              GeneralLinear.scalar z)) * k := by
        rw [D.restriction_entrywiseAut_conj, D.restriction_entrywiseAut_conj, ← hx, ← hg₁]
        have hx' : x = g₁ * (GeneralLinear.scalar z * k) := by
          rw [← hxk]; group
        rw [hx']
        group
      have hzc := Matrix.GeneralLinearGroup.scalar_commute z
        (ι (entrywiseAut τ₀ m (h₀⁻¹ * (t : GeneralLinear m E) * h₀)))
      rw [h1, ← hzc, inv_mul_cancel_left]
      constructor
      · intro hm
        have h2 := D.J.mul_mem (D.J.mul_mem hk hm) (D.J.inv_mem hk)
        rwa [show k * (k⁻¹ * ι (entrywiseAut τ₀ m (h₀⁻¹ * (t : GeneralLinear m E) * h₀)) * k) *
          k⁻¹ = ι (entrywiseAut τ₀ m (h₀⁻¹ * (t : GeneralLinear m E) * h₀)) by group] at h2
      · intro hm
        exact D.J.mul_mem (D.J.mul_mem (D.J.inv_mem hk) hm) hk
    rw [hval, hset]
    have hKpos : μH (D.galoisSubgroup τ : Set (GeneralLinear m E)) ≠ 0 :=
      (D.galoisSubgroup τ).isOpen.measure_ne_zero μH ⟨1, (D.galoisSubgroup τ).one_mem⟩
    have hKfin : μH (D.galoisSubgroup τ : Set (GeneralLinear m E)) ≠ ⊤ :=
      (D.isCompact_galoisSubgroup τ).measure_lt_top.ne
    have hKreal : (μH (D.galoisSubgroup τ : Set (GeneralLinear m E))).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨hKpos, hKfin⟩
    have hKc : ((μH (D.galoisSubgroup τ : Set (GeneralLinear m E))).toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hKreal
    rw [ENNReal.toReal_div, Complex.ofReal_div, div_eq_mul_inv]
    calc _ = (((μH (D.galoisSubgroup τ : Set (GeneralLinear m E))).toReal : ℂ)⁻¹ *
          ((μH (D.galoisSubgroup τ : Set (GeneralLinear m E))).toReal : ℂ)) *
          (A * Δ γ * φ (ι (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀))) *
            ((μT {t : glCentralizer γ |
              ι (entrywiseAut τ₀ m (h₀⁻¹ * (t : GeneralLinear m E) * h₀)) ∈ D.J}).toReal : ℂ)⁻¹) :=
          by ring
      _ = _ := by rw [inv_mul_cancel₀ hKc, one_mul]
  · -- no conjugate of `γ` meets the support
    have hzero : ∀ w : GeneralLinear m E, f' (w⁻¹ * γ * w) = 0 := by
      intro w
      rw [hf']
      simp only
      have : φ (ι (entrywiseAut τ m (w⁻¹ * γ * w))) = 0 := by
        by_contra h
        exact hτ ((D.mem_classSet γ τ).2 ⟨w, hφS _ h⟩)
      rw [this, mul_zero]
    have h0f : twistedOrbitFunction (MonoidHom.id (GeneralLinear m E)) γ f' = fun _ => 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h w => rw [twistedOrbitFunction_mk, MonoidHom.id_apply, hzero w]
    refine ⟨?_, ?_⟩
    · rw [h0f]
      exact integrable_zero _ _ _
    · rw [orbitalIntegral_eq_zero_of_forall γ f' hzero ν, mul_zero]

omit [IsTopologicalGroup (GeneralLinear (m * d) F)] [T2Space (GeneralLinear (m * d) F)]
  [LocallyCompactSpace (GeneralLinear (m * d) F)] [SecondCountableTopology (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)] in
/-- The orbital integral of the Galois sum at `γ`, when `γ₀ = τ₀(h₀⁻¹ γ h₀)` has image in `S`:
it is `r · A Δ(γ) φ(ι γ₀) / μ_T(V)` with `r` the cardinality of the base set and
`V = {t | ι(τ₀(h₀⁻¹ t h₀)) ∈ J}`. -/
theorem orbitalIntegral_galoisSum (γ : GeneralLinear m E) (τ₀ : E ≃ₐ[F] E)
    (h₀ : GeneralLinear m E) (h0 : ι (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀)) ∈ D.S)
    (φ : GeneralLinear (m * d) F → ℂ) (hφS : ∀ g, φ g ≠ 0 → g ∈ D.S)
    (hφJ : ∀ x, ∀ k ∈ D.J, φ (k⁻¹ * x * k) = φ x) (Δ : GeneralLinear m E → ℂ)
    (hΔ : ∀ (τ : E ≃ₐ[F] E) (y : GeneralLinear m E),
      ι (entrywiseAut τ m (y⁻¹ * γ * y)) ∈ D.S → Δ (entrywiseAut τ m (y⁻¹ * γ * y)) = Δ γ)
    (A : ℂ) (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
    (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) μH μT ν) :
    orbitalIntegral γ ν (D.galoisSum μH (fun δ => A * Δ δ * φ (ι δ))) =
      (D.baseSet.card : ℂ) * (A * Δ γ * φ (ι (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀)))) *
        ((μT {t : glCentralizer γ |
          ι (entrywiseAut τ₀ m (h₀⁻¹ * (t : GeneralLinear m E) * h₀)) ∈ D.J}).toReal : ℂ)⁻¹ := by
  classical
  have hterm := fun τ => D.orbitalIntegral_term γ τ₀ h₀ h0 φ hφS hφJ Δ hΔ A μH μT ν hν τ
  set c : (E ≃ₐ[F] E) → ℂ := fun τ =>
    ((μH (D.galoisSubgroup τ : Set (GeneralLinear m E))).toReal : ℂ)⁻¹ with hc
  have hfun : twistedOrbitFunction (MonoidHom.id (GeneralLinear m E)) γ
        (D.galoisSum μH (fun δ => A * Δ δ * φ (ι δ))) =
      fun q => ∑ τ, c τ * twistedOrbitFunction (MonoidHom.id (GeneralLinear m E)) γ
        (fun h => A * Δ (entrywiseAut τ m h) * φ (ι (entrywiseAut τ m h))) q := by
    funext q
    induction q using Quotient.inductionOn with
    | h w => simp only [twistedOrbitFunction_mk, galoisSum, hc]
  have hsum : orbitalIntegral γ ν (D.galoisSum μH (fun δ => A * Δ δ * φ (ι δ))) =
      ∑ τ, c τ * orbitalIntegral γ ν
        (fun h => A * Δ (entrywiseAut τ m h) * φ (ι (entrywiseAut τ m h))) := by
    rw [orbitalIntegral, twistedOrbitalIntegral, hfun,
      integral_finsetSum _ (fun τ _ => (hterm τ).1.const_mul (c τ))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul]
    rfl
  rw [hsum, Finset.sum_congr rfl (fun τ _ => (hterm τ).2), Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, D.card_classSet h0]
  ring

omit [T2Space (GeneralLinear (m * d) F)] [LocallyCompactSpace (GeneralLinear (m * d) F)]
  [SecondCountableTopology (GeneralLinear (m * d) F)] [IsTopologicalGroup (GeneralLinear m E)]
  [T2Space (GeneralLinear m E)] [LocallyCompactSpace (GeneralLinear m E)]
  [SecondCountableTopology (GeneralLinear m E)] [Fintype (E ≃ₐ[F] E)] in
/-- Measures of the stabilizer sets on the two centralizers agree when the centralizer measures
correspond under the restriction embedding. -/
theorem measure_stabilizer_eq (γ : GeneralLinear m E) (τ₀ : E ≃ₐ[F] E) (h₀ : GeneralLinear m E)
    (μTH : Measure (glCentralizer γ))
    (μTG : Measure (glCentralizer (restrictionEmbedding b m γ)))
    (hmap : Measure.map (fun t : glCentralizer γ => ι (t : GeneralLinear m E)) μTH =
      Measure.map (fun t : glCentralizer (ι γ) => (t : GeneralLinear (m * d) F)) μTG) :
    μTH {t : glCentralizer γ |
        ι (entrywiseAut τ₀ m (h₀⁻¹ * (t : GeneralLinear m E) * h₀)) ∈ D.J} =
      μTG {t : glCentralizer (ι γ) |
        (ι h₀ * (D.galoisMatrix τ₀)⁻¹)⁻¹ * (t : GeneralLinear (m * d) F) *
          (ι h₀ * (D.galoisMatrix τ₀)⁻¹) ∈ D.J} := by
  set g₁ : GeneralLinear (m * d) F := ι h₀ * (D.galoisMatrix τ₀)⁻¹
  set P : Set (GeneralLinear (m * d) F) := {x | g₁⁻¹ * x * g₁ ∈ D.J} with hP
  have hPo : IsOpen P := D.J.isOpen.preimage
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hPm : MeasurableSet P := hPo.measurableSet
  have h1 : {t : glCentralizer γ |
        ι (entrywiseAut τ₀ m (h₀⁻¹ * (t : GeneralLinear m E) * h₀)) ∈ D.J} =
      (fun t : glCentralizer γ => ι (t : GeneralLinear m E)) ⁻¹' P := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hP, g₁]
    rw [D.restriction_entrywiseAut_conj]
  have hmH : Measurable (fun t : glCentralizer γ => ι (t : GeneralLinear m E)) :=
    (D.continuous_restriction.comp continuous_subtype_val).measurable
  have hmG : Measurable (fun t : glCentralizer (ι γ) => (t : GeneralLinear (m * d) F)) :=
    continuous_subtype_val.measurable
  rw [h1, ← Measure.map_apply hmH hPm, hmap, Measure.map_apply hmG hPm]
  rfl

omit [T2Space (GeneralLinear m E)] [LocallyCompactSpace (GeneralLinear m E)]
  [SecondCountableTopology (GeneralLinear m E)] [IsTopologicalGroup (GeneralLinear m E)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)] [Fintype (E ≃ₐ[F] E)] in
/-- The `κ`-orbital integral of `φ` at the image of `γ`, when `γ₀ = τ₀(h₀⁻¹ γ h₀)` has image in
`S`: it is `φ(ι γ₀) μ_G(J) / μ_T(V)` with `V = {t | g₁⁻¹ t g₁ ∈ J}` and `g₁ = ι(h₀) s_{τ₀}⁻¹`. -/
theorem kappaOrbitalIntegral_eq (γ : GeneralLinear m E) (τ₀ : E ≃ₐ[F] E) (h₀ : GeneralLinear m E)
    (h0 : ι (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀)) ∈ D.S)
    (hκT : ∀ c ∈ glCentralizer (ι γ), (κ.comp GeneralLinear.determinant) c = 1)
    (φ : GeneralLinear (m * d) F → ℂ) (hφS : ∀ g, φ g ≠ 0 → g ∈ D.S)
    (hφJ : ∀ x, ∀ k ∈ D.J, φ (k⁻¹ * x * k) = φ x)
    (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
    (μT : Measure (glCentralizer (ι γ))) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer (ι γ))))
    (hν : IsCompatible (glCentralizer (ι γ)) μG μT ν) :
    kappaOrbitalIntegral κ (ι γ) ν φ =
      φ (ι (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀))) *
        ((μG (D.J : Set (GeneralLinear (m * d) F)) /
          μT {t : glCentralizer (ι γ) |
            (ι h₀ * (D.galoisMatrix τ₀)⁻¹)⁻¹ * (t : GeneralLinear (m * d) F) *
              (ι h₀ * (D.galoisMatrix τ₀)⁻¹) ∈ D.J}).toReal : ℂ) := by
  classical
  set g₁ : GeneralLinear (m * d) F := ι h₀ * (D.galoisMatrix τ₀)⁻¹ with hg₁
  have hTc : IsClosed ((glCentralizer (ι γ) : Subgroup (GeneralLinear (m * d) F)) :
      Set (GeneralLinear (m * d) F)) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id (ι γ)
  have : LocallyCompactSpace (glCentralizer (ι γ)) := hTc.locallyCompactSpace
  have : SecondCountableTopology (glCentralizer (ι γ)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : μT.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hγ₀ : g₁⁻¹ * ι γ * g₁ ∈ D.S := by
    rw [hg₁, ← D.restriction_entrywiseAut_conj]
    exact h0
  have hrigid : ∀ x : GeneralLinear (m * d) F, x⁻¹ * ι γ * x ∈ D.S →
      ∃ t ∈ glCentralizer (ι γ), ∃ k ∈ D.J, x = t * g₁ * k := by
    intro x hx
    obtain ⟨z, k, hk, hzk⟩ := D.rigid _ hγ₀ (g₁⁻¹ * x) (by
      have e : (g₁⁻¹ * x)⁻¹ * (g₁⁻¹ * ι γ * g₁) * (g₁⁻¹ * x) = x⁻¹ * ι γ * x := by group
      rw [e]
      exact hx)
    refine ⟨GeneralLinear.scalar z, glScalar_mem_glCentralizer z (ι γ), k, hk, ?_⟩
    have hc : GeneralLinear.scalar z * g₁ = g₁ * GeneralLinear.scalar z :=
      Matrix.GeneralLinearGroup.scalar_commute z g₁
    rw [hc, mul_assoc, ← hzk]
    group
  have hinv : ∀ k ∈ D.J, φ (k⁻¹ * (g₁⁻¹ * ι γ * g₁) * k) = φ (g₁⁻¹ * ι γ * g₁) :=
    fun k hk => hφJ _ k hk
  rw [kappaOrbitalIntegral, dite_eq_left_of_eq_true (eq_true hκT),
    weightedOrbitalIntegral_eq_of_rigid (ι γ) μG μT (κ.comp GeneralLinear.determinant) hκT D.J
      D.isCompact_J (fun k hk => D.kappa_J k hk) φ D.S hφS g₁ hrigid hinv ν hν]
  have hω : ((κ.comp GeneralLinear.determinant) g₁ : ℂ) = 1 := by
    rw [MonoidHom.comp_apply, hg₁, map_mul, map_inv, map_mul, map_inv, D.kappa_restriction,
      D.kappa_galoisMatrix, inv_one, mul_one, Circle.coe_one]
  rw [hω, one_mul, hg₁, ← D.restriction_entrywiseAut_conj]

omit [IsTopologicalGroup (GeneralLinear (m * d) F)] [T2Space (GeneralLinear (m * d) F)]
  [LocallyCompactSpace (GeneralLinear (m * d) F)] [SecondCountableTopology (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)] in
/-- At an element `γ₀` whose image lies in `S`, the orbital integral of the Galois sum is
nonzero as soon as `A`, `Δ(γ₀)` and `φ(ι γ₀)` are. -/
theorem orbitalIntegral_galoisSum_ne_zero (γ₀ : GeneralLinear m E) (hγ₀ : ι γ₀ ∈ D.S)
    (φ : GeneralLinear (m * d) F → ℂ) (hφS : ∀ g, φ g ≠ 0 → g ∈ D.S)
    (hφJ : ∀ x, ∀ k ∈ D.J, φ (k⁻¹ * x * k) = φ x) (Δ : GeneralLinear m E → ℂ)
    (hΔ : ∀ (τ : E ≃ₐ[F] E) (y : GeneralLinear m E),
      ι (entrywiseAut τ m (y⁻¹ * γ₀ * y)) ∈ D.S → Δ (entrywiseAut τ m (y⁻¹ * γ₀ * y)) = Δ γ₀)
    (hΔ0 : Δ γ₀ ≠ 0) (hφ0 : φ (ι γ₀) ≠ 0) (A : ℂ) (hA : A ≠ 0)
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
    (μT : Measure (glCentralizer γ₀)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer γ₀)))
    (hν : IsCompatible (glCentralizer γ₀) μH μT ν) :
    orbitalIntegral γ₀ ν (D.galoisSum μH (fun δ => A * Δ δ * φ (ι δ))) ≠ 0 := by
  have h1 : entrywiseAut (1 : E ≃ₐ[F] E) m ((1 : GeneralLinear m E)⁻¹ * γ₀ * 1) = γ₀ := by
    rw [entrywiseAut_one_apply, inv_one, one_mul, mul_one]
  have h0 : ι (entrywiseAut (1 : E ≃ₐ[F] E) m ((1 : GeneralLinear m E)⁻¹ * γ₀ * 1)) ∈ D.S := by
    rw [h1]
    exact hγ₀
  rw [D.orbitalIntegral_galoisSum γ₀ 1 1 h0 φ hφS hφJ Δ hΔ A μH μT ν hν, h1]
  have hTc : IsClosed ((glCentralizer γ₀ : Subgroup (GeneralLinear m E)) :
      Set (GeneralLinear m E)) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id γ₀
  have hset : {t : glCentralizer γ₀ |
        ι (entrywiseAut (1 : E ≃ₐ[F] E) m ((1 : GeneralLinear m E)⁻¹ *
          (t : GeneralLinear m E) * 1)) ∈ D.J} =
      Subtype.val ⁻¹' {h : GeneralLinear m E | ι (entrywiseAut (1 : E ≃ₐ[F] E) m h) ∈ D.J} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, inv_one, one_mul, mul_one]
  have hopen : IsOpen (Subtype.val ⁻¹' {h : GeneralLinear m E | ι (entrywiseAut (1 : E ≃ₐ[F] E) m h) ∈ D.J} :
      Set (glCentralizer γ₀)) :=
    (D.galoisSubgroup 1).isOpen.preimage continuous_subtype_val
  have hpos : μT (Subtype.val ⁻¹' {h : GeneralLinear m E | ι (entrywiseAut (1 : E ≃ₐ[F] E) m h) ∈ D.J}) ≠ 0 :=
    hopen.measure_ne_zero μT ⟨1, by
      change ι (entrywiseAut (1 : E ≃ₐ[F] E) m 1) ∈ D.J
      rw [map_one, map_one]
      exact D.J.one_mem⟩
  have hfin : μT (Subtype.val ⁻¹' {h : GeneralLinear m E | ι (entrywiseAut (1 : E ≃ₐ[F] E) m h) ∈ D.J}) ≠ ⊤ :=
    (hTc.isClosedEmbedding_subtypeVal.isCompact_preimage (D.isCompact_preimage 1)).measure_lt_top.ne
  rw [hset]
  have hr : (D.baseSet.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (D.baseSet_card_pos h0).ne'
  have hV : ((μT (Subtype.val ⁻¹' {h : GeneralLinear m E | ι (entrywiseAut (1 : E ≃ₐ[F] E) m h) ∈ D.J})).toReal :
      ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨hpos, hfin⟩)
  exact mul_ne_zero (mul_ne_zero hr (mul_ne_zero (mul_ne_zero hA hΔ0) hφ0)) (inv_ne_zero hV)

end AuxiliaryMatchingInput

end Orbital

section Matching

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E] {d m : ℕ}
variable [IsTopologicalGroup (GeneralLinear (m * d) F)] [T2Space (GeneralLinear (m * d) F)]
  [LocallyCompactSpace (GeneralLinear (m * d) F)] [SecondCountableTopology (GeneralLinear (m * d) F)]
variable [T2Space (GeneralLinear m E)]
  [LocallyCompactSpace (GeneralLinear m E)] [SecondCountableTopology (GeneralLinear m E)]
variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
variable [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
variable {b : Module.Basis (Fin d) F E} {κ : Fˣ →* Circle} (D : AuxiliaryMatchingInput m b κ)
variable [Fintype (E ≃ₐ[F] E)]

namespace AuxiliaryMatchingInput

local notation "ι" => restrictionEmbedding b m

/-- The test on `GL_m(E)` attached to `φ`: the Galois sum of
`f₁ = (μ_G(J) / r) · Δ · (φ ∘ ι)`, with `Δ` the transfer factor and `r` the cardinality of the
base set. -/
def auxiliaryTest (σ₀ : E ≃ₐ[F] E) (e₀ : E) (μG : Measure (GeneralLinear (m * d) F))
    (μH : Measure (GeneralLinear m E)) (φ : GeneralLinear (m * d) F → ℂ) :
    GeneralLinear m E → ℂ :=
  D.galoisSum μH (fun δ => (((μG (D.J : Set (GeneralLinear (m * d) F))).toReal : ℂ) /
    (D.baseSet.card : ℂ)) * inductionTransferFactor b κ σ₀ e₀ δ * φ (ι δ))

/-- **Matching at one element.** Under the hypotheses of `AuxiliaryMatchingInput`, the
conjugacy lemma (Lemma 1 of Henniart–Herb, A.2) at `γ` (`hL1`), invariance of the transfer factor along the conjugates landing in `S`, and
triviality of `κ ∘ det` on the centralizer, `φ` and `auxiliaryTest` match at `γ`. -/
theorem kappaMatchAt_auxiliaryTest (σ₀ : E ≃ₐ[F] E) (e₀ : E) (γ : GeneralLinear m E)
    (hκT : ∀ c ∈ glCentralizer (ι γ), (κ.comp GeneralLinear.determinant) c = 1)
    (hL1 : (∃ x : GeneralLinear (m * d) F, x⁻¹ * ι γ * x ∈ D.S) →
      ∃ (τ₀ : E ≃ₐ[F] E) (h₀ : GeneralLinear m E), ι (entrywiseAut τ₀ m (h₀⁻¹ * γ * h₀)) ∈ D.S)
    (hΔ : ∀ (τ : E ≃ₐ[F] E) (y : GeneralLinear m E),
      ι (entrywiseAut τ m (y⁻¹ * γ * y)) ∈ D.S →
        inductionTransferFactor b κ σ₀ e₀ (entrywiseAut τ m (y⁻¹ * γ * y)) =
          inductionTransferFactor b κ σ₀ e₀ γ)
    (φ : GeneralLinear (m * d) F → ℂ) (hφS : ∀ g, φ g ≠ 0 → g ∈ D.S)
    (hφJ : ∀ x, ∀ k ∈ D.J, φ (k⁻¹ * x * k) = φ x)
    (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure] :
    KappaMatchAt b κ σ₀ e₀ μG μH φ (D.auxiliaryTest σ₀ e₀ μG μH φ) γ := by
  classical
  intro μTH _ _ μTG _ _ νH νG hνH hνG hmap
  by_cases hex : ∃ x : GeneralLinear (m * d) F, x⁻¹ * ι γ * x ∈ D.S
  · obtain ⟨τ₀, h₀, h0⟩ := hL1 hex
    rw [D.kappaOrbitalIntegral_eq γ τ₀ h₀ h0 hκT φ hφS hφJ μG μTG νG hνG, auxiliaryTest,
      D.orbitalIntegral_galoisSum γ τ₀ h₀ h0 φ hφS hφJ _ hΔ _ μH μTH νH hνH,
      D.measure_stabilizer_eq γ τ₀ h₀ μTH μTG hmap, ENNReal.toReal_div, Complex.ofReal_div]
    have hr : (D.baseSet.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (D.baseSet_card_pos h0).ne'
    field_simp
  · have hG : kappaOrbitalIntegral κ (ι γ) νG φ = 0 := by
      rw [kappaOrbitalIntegral, dite_eq_left_of_eq_true (eq_true hκT)]
      refine weightedOrbitalIntegral_eq_zero_of_forall (ι γ) _ hκT φ (fun x => ?_) νG
      by_contra h
      exact hex ⟨x, hφS _ h⟩
    have hH : orbitalIntegral γ νH (D.auxiliaryTest σ₀ e₀ μG μH φ) = 0 := by
      refine orbitalIntegral_eq_zero_of_forall γ _ (fun y => ?_) νH
      refine Finset.sum_eq_zero fun τ _ => ?_
      have : φ (ι (entrywiseAut τ m (y⁻¹ * γ * y))) = 0 := by
        by_contra h
        have hS := hφS _ h
        rw [D.restriction_entrywiseAut_conj] at hS
        exact hex ⟨_, hS⟩
      dsimp only
      rw [this, mul_zero, mul_zero]
    rw [hG, hH, mul_zero]

end AuxiliaryMatchingInput

end Matching

end Langlands.BaseChange
