import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof

/-! # Positive systems and compact Cartan characters under translation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

/-- A regular sum of two dominant forms has the same positive system. -/
theorem positiveRootsOfForm_add_eq_of_dominant (h𝔱 : R.IsCompactCartan 𝔱)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam mu : 𝔱 →ₗ[ℝ] ℂ}
    (hlam : R.IsDominant 𝔱 Δ lam) (hmu : R.IsDominant 𝔱 Δ mu)
    (hreg : R.IsRegularParameter 𝔱 (lam + mu)) :
    R.positiveRootsOfForm 𝔱 (lam + mu) = Δ := by
  have hsub : Δ ⊆ R.positiveRootsOfForm 𝔱 (lam + mu) := by
    intro α hα
    have hroot := IsPositiveSystem.isRoot R 𝔱 hΔ hα
    refine ⟨hroot, lt_of_le_of_ne ?_ (hreg α hroot).symm⟩
    simpa only [rootPairing, LinearMap.add_apply, Complex.add_im] using
      add_nonneg (hlam α hα) (hmu α hα)
  obtain ⟨Y, _, hY⟩ := (compactCartanCharacterData R 𝔱 h𝔱).2.2.2.1 _ hreg
  obtain ⟨X, hX, hpos⟩ := hΔ
  refine Set.Subset.antisymm ?_ hsub
  intro α hα
  by_contra hn
  obtain ⟨hre, hneg⟩ := compactCartanRootNegation R 𝔱 h𝔱 α hα.1
  have him : (α X).im ≠ 0 := fun he => hX α hα.1 (Complex.ext (hre X) he)
  have hx : ¬ 0 < (α X).im := fun h => hn (hpos.symm ▸ ⟨hα.1, h⟩)
  have hnegΔ : -α ∈ Δ := by
    rw [hpos]
    exact ⟨hneg, by
      simpa only [LinearMap.neg_apply, Complex.neg_im, neg_pos] using
        lt_of_le_of_ne (le_of_not_gt hx) him⟩
  have hy : 0 < (α Y).im := (hY ▸ hα).2
  have hny : 0 < ((-α) Y).im := (hY ▸ hsub hnegΔ).2
  simp only [LinearMap.neg_apply, Complex.neg_im, neg_pos] at hny
  exact (not_lt_of_gt hy) hny

/-- Conjugation of the compact Cartan subgroup by its compact Weyl group. -/
def compactWeylConjugation : R.compactWeylGroup 𝔱 →* MulAut (R.compactCartanSubgroup 𝔱) :=
  let c := weylConjugation (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
  QuotientGroup.lift c.ker c le_rfl

/-- A representative of a Weyl element acts on the compact Cartan subgroup by conjugation. -/
theorem compactWeylConjugation_mk
    (n : weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱))
    (b : R.compactCartanSubgroup 𝔱) :
    (R.compactWeylConjugation 𝔱 (QuotientGroup.mk n) b : G) = (n : G) * b * (n : G)⁻¹ :=
  rfl

/-- The compact Weyl action on the compact Cartan subgroup is continuous in the subgroup variable. -/
theorem continuous_compactWeylConjugation (w : R.compactWeylGroup 𝔱) :
    Continuous (R.compactWeylConjugation 𝔱 w) := by
  refine QuotientGroup.induction_on w fun n => ?_
  apply Continuous.subtype_mk
  change Continuous (fun b : R.compactCartanSubgroup 𝔱 => (n : G) * (b : G) * (n : G)⁻¹)
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

/-- Pulling a compact Cartan character back by the inverse Weyl conjugation transports its
differential by the Weyl action on forms. -/
theorem IsCharacterDifferential.comp_compactWeylConjugation_inv
    {η : R.compactCartanSubgroup 𝔱 →* ℂˣ} {mu : 𝔱 →ₗ[ℝ] ℂ}
    (hη : R.IsCharacterDifferential 𝔱 η mu)
    (n : weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱))
    (hn : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱) :
    R.IsCharacterDifferential 𝔱
      (η.comp (R.compactWeylConjugation 𝔱 ((QuotientGroup.mk n : R.compactWeylGroup 𝔱)⁻¹)).toMonoidHom)
      (R.weylAct 𝔱 (n : G) hn mu) := by
  intro X b hb
  have hinv : (QuotientGroup.mk n : R.compactWeylGroup 𝔱)⁻¹ = QuotientGroup.mk n⁻¹ :=
    (map_inv (QuotientGroup.mk'
      (weylConjugation (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)).ker) n).symm
  rw [hinv]
  exact hη ⟨R.adjoint (n : G)⁻¹ X, hn X X.2⟩ _ (by
    change (R.compactWeylConjugation 𝔱 (QuotientGroup.mk n⁻¹) b : G) =
      R.exp (R.adjoint (n : G)⁻¹ X)
    rw [R.compactWeylConjugation_mk, Subgroup.coe_inv, hb, R.exp_adjoint_eq, inv_inv])

/-- Multiplying a numerator character of parameter `lam + mu` by the inverse of the
Weyl-translated character of differential `mu` gives a numerator character of parameter `lam`. -/
theorem translate_compactCartanNumeratorCharacter
    (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) {lam mu : 𝔱 →ₗ[ℝ] ℂ}
    {ξ : R.compactWeylGroup 𝔱 → (R.compactCartanSubgroup 𝔱 →* ℂˣ)}
    {η : R.compactCartanSubgroup 𝔱 →* ℂˣ}
    (hξ : ∀ w, Continuous (ξ w)) (hη : Continuous η)
    (hdiff : R.IsCharacterDifferential 𝔱 η mu)
    (hξdiff : ∀ (n : weylNormalizer (Subgroup.connectedComponentOfOne G)
        (R.compactCartanSubgroup 𝔱)) (hn : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱),
        R.IsCharacterDifferential 𝔱 (ξ (QuotientGroup.mk n))
          (R.weylAct 𝔱 (n : G) hn (lam + mu) - rho Δ)) :
    ∃ ξ' : R.compactWeylGroup 𝔱 → (R.compactCartanSubgroup 𝔱 →* ℂˣ),
      (∀ w b, ξ' w b = ξ w b * (η (R.compactWeylConjugation 𝔱 w⁻¹ b))⁻¹) ∧
      (∀ w, Continuous (ξ' w)) ∧
      ∀ (n : weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱))
        (hn : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱),
        R.IsCharacterDifferential 𝔱 (ξ' (QuotientGroup.mk n))
          (R.weylAct 𝔱 (n : G) hn lam - rho Δ) := by
  let pull (w : R.compactWeylGroup 𝔱) :=
    η.comp (R.compactWeylConjugation 𝔱 w⁻¹).toMonoidHom
  refine ⟨fun w => ξ w * (pull w)⁻¹, fun _ _ => rfl, ?_, ?_⟩
  · intro w
    exact (hξ w).mul (hη.comp (R.continuous_compactWeylConjugation 𝔱 w⁻¹)).inv
  · intro n hn X b hb
    have hpull := hdiff.comp_compactWeylConjugation_inv R 𝔱 n hn X b hb
    change (↑(ξ (QuotientGroup.mk n) b * (pull (QuotientGroup.mk n) b)⁻¹) : ℂ) = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val, hξdiff n hn X b hb]
    change (↑(pull (QuotientGroup.mk n) b) : ℂ) = _ at hpull
    rw [hpull, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    simp only [LinearMap.sub_apply, weylAct_apply, LinearMap.add_apply]
    abel

end Langlands.RealReductive.RealReductiveGroup
