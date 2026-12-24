import Langlands.HarmonicAnalysis.RenardHomogeneousAveragingProof
import Langlands.Endoscopy.EllipticSL2.AuxiliaryTopology
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Finite interpolation of character integrals on compact abelian groups -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.EllipticSL2

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (dt : Measure G)

/-- The trace of a test in a one-dimensional representation, with no conjugation. -/
def characterIntegral (g : G → ℂ) (θ : G →ₜ* ℂˣ) : ℂ := ∫ z, g z * (θ z : ℂ) ∂dt

variable [dt.IsHaarMeasure]

omit [T2Space G] [CompactSpace G] [dt.IsHaarMeasure] in
theorem characterIntegral_inv [Measure.IsInvInvariant dt] {g : G → ℂ}
    (hg : ∀ z, g z⁻¹ = g z) (θ : G →ₜ* ℂˣ) :
    characterIntegral dt g θ⁻¹ = characterIntegral dt g θ := by
  unfold characterIntegral
  rw [← integral_inv_eq_self (fun z => g z * (θ z : ℂ)) dt]
  simp_rw [hg, map_inv]
  rfl

omit [T2Space G] [CompactSpace G] in
theorem characterIntegral_translate {g : G → ℂ} (a : G) (ha : ∀ z, g (z * a) = g z)
    (θ : G →ₜ* ℂˣ) (hθ : characterIntegral dt g θ ≠ 0) : θ a = 1 := by
  have he := integral_mul_left_eq_self (μ := dt) (fun z => g z * (θ z : ℂ)) a
  simp_rw [mul_comm a, ha, map_mul, Units.val_mul, ← mul_assoc] at he
  rw [integral_mul_const] at he
  exact Units.ext (mul_left_cancel₀ hθ (he.trans (mul_one _).symm))

omit [T2Space G] [CompactSpace G] in
theorem characterIntegral_one (θ : G →ₜ* ℂˣ) [Decidable (θ = 1)] :
    characterIntegral dt (fun _ => 1) θ = if θ = 1 then (dt.real Set.univ : ℂ) else 0 := by
  split
  · next h => subst θ; simp [characterIntegral, integral_const]
  · next h =>
      by_contra he
      exact h (DFunLike.ext _ _ fun a => characterIntegral_translate dt a (fun _ => rfl) θ he)

variable (c : (G →ₜ* ℂˣ) → ℂ) (hc : (Function.support c).Finite)

/-- A finite linear combination of inverse characters, normalized by the torus volume. -/
def characterPolynomial (z : G) : ℂ :=
  ∑ θ ∈ hc.toFinset, (c θ / (dt.real Set.univ : ℂ)) * (θ⁻¹ z : ℂ)

omit [T2Space G] [CompactSpace G] [dt.IsHaarMeasure] [BorelSpace G] [IsTopologicalGroup G] in
theorem characterPolynomial_inv (he : ∀ θ, c θ⁻¹ = c θ) (z : G) :
    characterPolynomial dt c hc z⁻¹ = characterPolynomial dt c hc z := by
  unfold characterPolynomial
  refine Finset.sum_bij (fun θ _ => θ⁻¹) ?_ (fun _ _ _ _ h => inv_injective h) ?_ ?_
  · intro θ h
    simpa [Function.mem_support, he] using h
  · intro θ h
    exact ⟨θ⁻¹, by simpa [Function.mem_support, he] using h,
      DFunLike.ext _ _ fun x => inv_inv (θ x)⟩
  · intro θ _
    rw [he, map_inv]
    rfl

omit [T2Space G] in
theorem characterIntegral_polynomial (ψ : G →ₜ* ℂˣ) :
    characterIntegral dt (characterPolynomial dt c hc) ψ = c ψ := by
  classical
  have hvol : (dt.real Set.univ : ℂ) ≠ 0 := by
    exact_mod_cast (measureReal_univ_pos (μ := dt)).ne'
  unfold characterIntegral characterPolynomial
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · have he (θ : G →ₜ* ℂˣ) :
        (∫ z, (θ⁻¹ z : ℂ) * (ψ z : ℂ) ∂dt) =
          if θ = ψ then (dt.real Set.univ : ℂ) else 0 := by
      simpa [characterIntegral, inv_mul_eq_one] using characterIntegral_one dt (θ⁻¹ * ψ)
    simp_rw [integral_const_mul, he, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    by_cases h : c ψ = 0 <;> simp [Function.mem_support, h, hvol]
  · intro θ _
    exact (continuous_const.mul ((Units.continuous_val.comp θ⁻¹.continuous).mul
      (Units.continuous_val.comp ψ.continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

section Profinite

variable [TotallyDisconnectedSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
theorem continuousCharacter_isLocallyConstant (θ : G →ₜ* ℂˣ) :
    IsLocallyConstant (fun z => (θ z : ℂ)) := by
  have : NonarchimedeanGroup G := by
    refine { is_nonarchimedean := fun U hU => ?_ }
    obtain ⟨V, _, hV⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨V, hV⟩
  exact Langlands.RankinSelberg.isLocallyConstant_of_continuous_complex_character
    θ.toMonoidHom θ.continuous

omit [BorelSpace G] [dt.IsHaarMeasure] in
theorem characterPolynomial_isLocallyConstant :
    IsLocallyConstant (characterPolynomial dt c hc) := by
  classical
  unfold characterPolynomial
  induction hc.toFinset using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const 0
  | @insert θ s h ih =>
    simp_rw [Finset.sum_insert h]
    exact ((IsLocallyConstant.const _).mul (continuousCharacter_isLocallyConstant θ⁻¹)).add ih

theorem characterIntegral_support_finite (g : SchwartzBruhat G) :
    (Function.support (characterIntegral dt g)).Finite := by
  obtain ⟨K, _, hK⟩ := HomogeneousFunctions.Renard.exists_right_stabilizer_test g
  have : Finite (G ⧸ K.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ K.isOpen
  let q := QuotientGroup.mk' K.toSubgroup
  let S : Set (G →* ℂˣ) := Set.range (fun χ : G ⧸ K.toSubgroup →* ℂˣ => χ.comp q)
  have hs : S.Finite := Set.finite_range _
  have hi : Function.Injective (fun θ : G →ₜ* ℂˣ => θ.toMonoidHom) :=
    fun _ _ h => DFunLike.ext _ _ fun x => DFunLike.congr_fun h x
  refine (hs.preimage hi.injOn).subset ?_
  intro θ hθ
  have hk : K.toSubgroup ≤ θ.toMonoidHom.ker := fun a ha =>
    characterIntegral_translate dt a (hK ⟨a,ha⟩) θ hθ
  exact ⟨QuotientGroup.lift _ θ.toMonoidHom hk, rfl⟩

/-- Exact image on inversion-invariant locally constant tests. -/
theorem exists_even_characterIntegral_iff [Measure.IsInvInvariant dt] :
    (∃ g : SchwartzBruhat G, (∀ z, g z⁻¹ = g z) ∧ characterIntegral dt g = c) ↔
      (Function.support c).Finite ∧ ∀ θ, c θ⁻¹ = c θ := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨characterIntegral_support_finite dt g, characterIntegral_inv dt hg⟩
  · rintro ⟨hs,he⟩
    exact ⟨⟨characterPolynomial dt c hs, characterPolynomial_isLocallyConstant dt c hs,
      HasCompactSupport.of_compactSpace _⟩, characterPolynomial_inv dt c hs he,
        funext (characterIntegral_polynomial dt c hs)⟩

end Profinite

end Langlands.Endoscopy.EllipticSL2
