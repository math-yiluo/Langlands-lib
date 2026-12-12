import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylParameters
import Langlands.Covering.KazhdanPatterson.KPSectionWeylAverage

/-!
# Weyl transport of a star character

Pullback by inverse Weyl conjugation transports the inducing character to the
conjugate torus subgroup and preserves its rational triviality.
-/

namespace Langlands.KazhdanPatterson

open Filter Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global NumberField
open GroupScheme.GeneralLinear (diagonalMatrixUnits permGL)

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (w : Equiv.Perm (Fin r)) (H : Subgroup D.cocycle.Extension)

local notation "M" => kpPowerCenterPreimage D c
local notation "a" => σ (permGL K w)
local notation "H'" => H.map ((MulAut.conj a) : D.cocycle.Extension →* D.cocycle.Extension)
local notation "e" => (MulEquiv.subgroupMap (MulAut.conj a) H : H ≃* H')

/-- A star character transports to the conjugate subgroup and extends the Weyl
conjugate of its restriction to the power-center subgroup. -/
def KPStarWeylCharacterStatement [∀ q, IsTopologicalGroup (D.localCocycle q).Extension] : Prop :=
  ∀ (hc : M ≤ H) (ω : M →* ℂˣ) (χ : H →* ℂˣ),
    IsKPStarCharacter D c σ H hc ω χ →
    ∃ (hc' : M ≤ H') (χ' : H' →* ℂˣ),
      IsKPStarCharacter D c σ H' hc' (kpEisensteinWeylCharacter D c σ hσ w ω) χ' ∧
      ∀ h : H, χ' (e h) = χ h

theorem exists_kpStarWeylCharacter [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
    (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension)) :
    KPStarWeylCharacterStatement D c σ hσ w H := by
  intro hc ω χ hχ
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨hcont, hext, hrat⟩ := hχ
  let ω' := kpEisensteinWeylCharacter D c σ hσ w ω
  have hw : IsConjugateCharacter a ω ω' :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ w ω ω').mpr rfl
  have hn : a ∈ Subgroup.normalizer (M : Set _) := hw.choose
  let e₀ := Subgroup.normalizerMonoidHom M (⟨a, hn⟩ : Subgroup.normalizer (M : Set _))⁻¹
  have he₀ (m : M) : (e₀ m : D.cocycle.Extension) = a⁻¹ * m * a := by
    change a⁻¹ * (m : D.cocycle.Extension) * (a⁻¹)⁻¹ = _
    rw [inv_inv]
  have hc' : M ≤ H' := by
    intro m hm
    let m₀ : M := ⟨m, hm⟩
    refine ⟨e₀ m₀, hc (e₀ m₀).2, ?_⟩
    change a * (e₀ m₀ : D.cocycle.Extension) * a⁻¹ = m
    rw [he₀]
    change a * (a⁻¹ * m * a) * a⁻¹ = m
    group
  let eInv : H' ≃* H := MulEquiv.symm e
  let χ' : H' →* ℂˣ := χ.comp eInv.toMonoidHom
  refine ⟨hc', χ', ⟨?_, ?_, ?_⟩, ?_⟩
  · have hinv : Continuous (eInv : H' → H) :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    exact hcont.comp hinv
  · intro m
    change χ (eInv ⟨m, hc' m.2⟩) = ω' m
    calc
      χ (eInv ⟨m, hc' m.2⟩) = χ ⟨e₀ m, hc (e₀ m).2⟩ :=
        congrArg χ (Subtype.ext (he₀ m).symm)
      _ = ω (e₀ m) := hext (e₀ m)
      _ = ω' m := (hw.apply_eq (he₀ m)).symm
  · intro t h hh
    apply hrat (t ∘ w) (eInv h)
    change a⁻¹ * (h : D.cocycle.Extension) * a = _
    rw [hh, ← map_inv, ← map_mul, ← map_mul, permGL_inv_mul_diagonalMatrixUnits_mul]
  · intro h
    change χ (MulEquiv.symm e (e h)) = χ h
    rw [MulEquiv.symm_apply_apply]

end Langlands.KazhdanPatterson
