import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactorParameters
import Langlands.Representation.Archimedean.SmoothDerivative
import Langlands.Representation.Archimedean.SmoothKFiniteAdmissibility

/-! # Realizing Hilbert GL representations by their smooth coefficients -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open scoped _root_.Matrix Matrix.Norms.Operator Manifold ContDiff TensorProduct

universe w

section Coefficient

variable {G : Type} [Group G] [TopologicalSpace G]
    (τ : HilbertRepresentation.{0,w} G) (ℓ : τ.Space →L[ℂ] ℂ)

/-- The coefficient with fixed continuous functional `ℓ`. -/
def coefficient : τ.Space →ₗ[ℂ] (G → ℂ) where
  toFun v g := ℓ (τ.action g v)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem coefficient_translate (g : G) (v : τ.Space) :
    coefficient τ ℓ (τ.action g v) = Whittaker.rightTranslation ℂ G g (coefficient τ ℓ v) := by
  funext x
  change ℓ (τ.action x (τ.action g v)) = ℓ (τ.action (x * g) v)
  rw [map_mul]
  rfl

theorem coefficient_injective (hi : τ.IsIrreducible) (hℓ : ℓ ≠ 0) :
    Function.Injective (coefficient τ ℓ) := by
  have hc : Continuous (coefficient τ ℓ) := continuous_pi fun g =>
    ℓ.continuous.comp (τ.action g).continuous
  have hclosed : IsClosed (LinearMap.ker (coefficient τ ℓ) : Set τ.Space) :=
    isClosed_eq hc continuous_const
  rcases hi.2 _ hclosed (fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [coefficient_translate, hv, map_zero]) with h | h
  · exact LinearMap.ker_eq_bot.mp h
  · exfalso
    apply hℓ
    ext v
    have hv : v ∈ LinearMap.ker (coefficient τ ℓ) := by rw [h]; trivial
    have he := congrFun (LinearMap.mem_ker.mp hv) 1
    change ℓ (τ.action 1 v) = 0 at he
    simpa using he

theorem coefficient_finite_iff (hi : τ.IsIrreducible) (hℓ : ℓ ≠ 0) (K : Subgroup G)
    (v : τ.Space) :
    coefficient τ ℓ v ∈ kFiniteVectors (Whittaker.rightTranslation ℂ G) K ↔
      v ∈ kFiniteVectors (linearRepresentation τ.action) K := by
  let V := Submodule.span ℂ (Set.range fun k : K => τ.action k.val v)
  have he : Submodule.span ℂ (Set.range fun k : K =>
        Whittaker.rightTranslation ℂ G k.val (coefficient τ ℓ v)) = V.map (coefficient τ ℓ) := by
    unfold V
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    exact funext fun k => (coefficient_translate τ ℓ k.val v).symm
  rw [mem_kFiniteVectors_iff, he]
  change FiniteDimensional ℂ (V.map (coefficient τ ℓ)) ↔ FiniteDimensional ℂ V
  let e := Submodule.equivMapOfInjective _ (coefficient_injective τ ℓ hi hℓ) V
  exact ⟨fun h => Module.Finite.equiv e.symm, fun h => Module.Finite.equiv e⟩

end Coefficient

variable {F : Type} [RCLike F] {n : ℕ}
    (τ : HilbertRepresentation.{0,w} (GeneralLinear n F)) (ℓ : τ.Space →L[ℂ] ℂ)

local notation "I" => matrixModel F n
local notation "K" => unitaryCompact F n

theorem coefficient_derivative (X : Matrix (Fin n) (Fin n) F) {v : τ.Space}
    (hv : Langlands.Archimedean.IsSmoothVector I τ.action v) :
    coefficient τ ℓ (lieDerivative I τ.action X v) = rightDerivative I X (coefficient τ ℓ v) := by
  funext g
  let L := ℓ.restrictScalars ℝ
  have hf : MDifferentiableAt I 𝓘(ℝ, τ.Space) (fun h => τ.action (g * h) v) 1 :=
    (hv.comp (contMDiff_mul_left (a := g))).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ, τ.Space) 𝓘(ℝ, ℂ) L (τ.action (g * 1) v) :=
    L.differentiableAt.mdifferentiableAt
  change ℓ (τ.action g (lieDerivative I τ.action X v)) =
    mfderiv I 𝓘(ℝ, ℂ) (L ∘ fun h => τ.action (g * h) v) 1 X
  rw [apply_lieDerivative I τ.action g X hv, mfderiv_comp 1 hL hf,
    ContinuousLinearMap.mfderiv_eq]
  rfl

/-- The full image of smooth vectors under the coefficient map. Its functions
are bounded by unitarity, so the height exponent can be taken to be zero. -/
def coefficientBlock (hu : τ.IsUnitary) : Block F n where
  space := (Langlands.Archimedean.smoothVectors I τ.action).map (coefficient τ ℓ)
  smooth := by
    rintro _ ⟨v, hv, rfl⟩
    exact (ℓ.restrictScalars ℝ).contDiff.contMDiff.comp
      ((Langlands.Archimedean.mem_smoothVectors_iff I τ.action v).mp hv)
  translate := by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨_, Langlands.Archimedean.isSmoothVector_apply I τ.action hv g,
      coefficient_translate τ ℓ g v⟩
  derivative := by
    rintro X _ ⟨v, hv, rfl⟩
    exact ⟨_, isSmoothVector_lieDerivative I τ.action X hv, coefficient_derivative τ ℓ X hv⟩
  moderateGrowth := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨‖ℓ‖ * ‖v‖, 0, fun g => ?_⟩
    rw [pow_zero, mul_one]
    have hn : ‖τ.action g v‖ = ‖v‖ := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu, ← norm_eq_sqrt_re_inner]
    exact (ℓ.le_opNorm (τ.action g v)).trans_eq (congrArg (‖ℓ‖ * ·) hn)

variable (hu : τ.IsUnitary) (hi : τ.IsIrreducible) (hℓ : ℓ ≠ 0)

include hi hℓ in
theorem coefficientBlock_finite : (coefficientBlock τ ℓ hu).KFinite =
    (kFiniteSmoothVectors I τ.action K).map (coefficient τ ℓ) := by
  ext f
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hf⟩
    exact ⟨v, ⟨hv, (coefficient_finite_iff τ ℓ hi hℓ K v).mp hf⟩, rfl⟩
  · rintro ⟨v, ⟨hv, hf⟩, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, (coefficient_finite_iff τ ℓ hi hℓ K v).mpr hf⟩

/-- The coefficient equivalence on smooth compact-finite vectors. -/
def coefficientEquiv (hi : τ.IsIrreducible) (hℓ : ℓ ≠ 0) :
    kFiniteSmoothVectors I τ.action K ≃ₗ[ℂ] (coefficientBlock τ ℓ hu).KFinite :=
  (Submodule.equivMapOfInjective _ (coefficient_injective τ ℓ hi hℓ)
    (kFiniteSmoothVectors I τ.action K)).trans
      (LinearEquiv.ofEq _ _ (coefficientBlock_finite τ ℓ hu hi hℓ).symm)

include hi hℓ in
theorem coefficientBlock_infinitesimal :
    IsInfinitesimallyEquivalent I τ.action K (coefficientBlock τ ℓ hu).space := by
  let e := coefficientEquiv τ ℓ hu hi hℓ
  let b := coefficientBlock τ ℓ hu
  refine ⟨e, fun k v => ?_, fun X v => ?_⟩
  · have ht : Whittaker.rightTranslation ℂ _ k.val (e v) ∈ b.KFinite := by
      rw [← toUnits_unitaryCompactMatrix F n k]
      exact (b.gkRep (unitaryCompactMatrix F n k) (e v)).property
    have h := (coefficient_translate τ ℓ k.val v.val).symm ▸
      (show Whittaker.rightTranslation ℂ _ k.val (coefficient τ ℓ v.val) ∈ b.KFinite from ht)
    rw [coefficientBlock_finite τ ℓ hu hi hℓ] at h
    obtain ⟨u, hu', he⟩ := h
    exact ⟨coefficient_injective τ ℓ hi hℓ he ▸ hu', coefficient_translate τ ℓ k.val v.val⟩
  · have ht : rightDerivative I X (coefficient τ ℓ v.val) ∈ b.KFinite := by
      change rightDerivative I X (e v) ∈ b.KFinite
      rw [← kFiniteLie_one_tmul_apply_coe _ b.smooth (fun k _ f hf => b.translate k f hf)
        b.derivative X (e v)]
      exact Subtype.property _
    rw [← coefficient_derivative τ ℓ X v.property.1, coefficientBlock_finite τ ℓ hu hi hℓ] at ht
    obtain ⟨u, hu', he⟩ := ht
    exact ⟨coefficient_injective τ ℓ hi hℓ he ▸ hu', coefficient_derivative τ ℓ X v.property.1⟩

/-- Multiplicities of compact types in a function block can be bounded using
an infinitesimally equivalent admissible Hilbert representation. -/
theorem block_admissible (b : Block F n)
    (h : IsInfinitesimallyEquivalent I τ.action K b.space)
    (ha : Langlands.Archimedean.IsAdmissible τ.action K) : IsAdmissibleGKModule b.gkRep := by
  obtain ⟨e, he, _⟩ := h
  let T : b.KFinite →ₗ[ℂ] τ.Space :=
    (kFiniteSmoothVectors I τ.action K).subtype.comp e.symm.toLinearMap
  have hT : Function.Injective T := Subtype.val_injective.comp e.symm.injective
  have hk (k : K) (v : b.KFinite) :
      T (b.gkRep (unitaryCompactMatrix F n k) v) = τ.action k.val (T v) := by
    obtain ⟨hv, hkv⟩ := he k (e.symm v)
    rw [e.apply_symm_apply] at hkv
    have heq : b.gkRep (unitaryCompactMatrix F n k) v =
        e ⟨τ.action k.val (e.symm v), hv⟩ := by
      apply Subtype.ext
      rw [hkv]
      change Whittaker.rightTranslation ℂ _ (Unitary.toUnits (unitaryCompactMatrix F n k)) v = _
      rw [toUnits_unitaryCompactMatrix]
    rw [heq]
    change (e.symm (e _) : τ.Space) = _
    rw [e.symm_apply_apply]
    rfl
  intro d ρ hρ
  let P := gkIntertwiners b.gkRep d ρ
  let Q := Langlands.Archimedean.intertwiners τ.action K d (ρ.comp (unitaryCompactMatrix F n))
  let f : P →ₗ[ℂ] Q :=
    LinearMap.codRestrict Q ((LinearMap.llcomp ℂ _ _ _ T).comp P.subtype) fun u => by
      intro k x
      change T (u.val (ρ (unitaryCompactMatrix F n k) *ᵥ x)) = τ.action k.val (T (u.val x))
      rw [u.property, hk]
  have : FiniteDimensional ℂ Q := ha d _ (hρ.comp (continuous_unitaryCompactMatrix F n))
  apply Module.Finite.of_injective f
  intro x y hxy
  exact Subtype.ext (LinearMap.ext fun v => hT (congrArg (fun q : Q => q.val v) hxy))

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
