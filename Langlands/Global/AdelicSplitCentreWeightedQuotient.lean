import Langlands.Global.AdelicSplitCentreLebesgueCoordinates

/-! # Integrals over `Γ \ G(𝔸)¹` as weighted integrals over `Γ \ G(𝔸)`

Let `Fg` be a function on `G(𝔸)`, left invariant under a discrete subgroup `Γ ⊆ G(𝔸)¹`, which is
an eigenfunction of the central points: `Fg(z(y) g) = E(y) Fg(g)`. For a weight `θ` on `ℝ^m` with
`∫ θ = 1`, the function `Φ(g) = Fg(g) θ(Y(g)) / E(Y(g))`, where `Y(g)` are the central coordinates
of `g`, satisfies `∫_{Γ \ G(𝔸)} Φ = ∫_{Γ \ G(𝔸)¹} Fg`
(`SplitCentreCoordinates.integrable_integral_quotient_iff_normOne_of_central`). The weight `θ`
makes the integral along `𝔞_G` equal to `1`, and the division by `E(Y(g))` cancels the
eigencharacter. This replaces an integral over `Γ \ G(𝔸)¹`, such as the `R`-term, over
`R(F) \ G(𝔸)¹`, of Lapid's integral `I_P` for a standard parabolic subgroup `R ⊆ P` (Lapid 2011,
§5.2, p.320), by an integral over `Γ \ G(𝔸)`, to which the Iwasawa decomposition of `G(𝔸)`
applies. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module TensorProduct Set
open scoped CategoryTheory.MonObj TensorProduct NNReal ENNReal CompactlySupported

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.SplitCentreCoordinates

open GroupScheme RealTorusSpace AdelicGroupPoints PositiveRealTorus RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T A : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {a : A.toGrp ⟶ G}
  (hG : IsConnectedReductive G) (ha : IsSplitComponent a) (hT : IsSplitTorus T.toGrp)
  (f : A ⟶ T) [Mono (CommGroupScheme.groupHom f).hom.hom.left]
  (hf : CommGroupScheme.groupHom f ≫ i = a)
  {m : ℕ} (b : Basis (Fin m) ℝ (relativeCentralDirections i))
  {I : Type} [Fintype I] (e : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hres : Function.Injective (characterRestrict a)) [(characterRestrict a).range.FiniteIndex]

/-- The central coordinates are left invariant under `G(𝔸)¹`. -/
theorem centralCoordinate_normOne_mul (n : normOneSubgroup F G) (g : AdelicGroupPoints F G) :
    centralCoordinate hG ha hT f hf b e hres ((n : AdelicGroupPoints F G) * g) =
      centralCoordinate hG ha hT f hf b e hres g := by
  set Ψ := normOneCentralHomeomorph hG ha hT f hf b e hres with hΨ
  have hg : g = ((Ψ.symm g).1 : AdelicGroupPoints F G) *
      centralPoint hG ha hT f hf b e (Ψ.symm g).2 :=
    (Ψ.apply_symm_apply g).symm.trans
      (normOneCentralHomeomorph_apply hG ha hT f hf b e hres (Ψ.symm g))
  have h1 : centralCoordinate hG ha hT f hf b e hres ((n : AdelicGroupPoints F G) *
      (((Ψ.symm g).1 : AdelicGroupPoints F G) * centralPoint hG ha hT f hf b e (Ψ.symm g).2)) =
      (Ψ.symm g).2 := by
    rw [← mul_assoc]
    exact centralCoordinate_mul_centralPoint hG ha hT f hf b e hres (n * (Ψ.symm g).1) _
  rw [← hg] at h1
  exact h1

include hres in
/-- **Integrals over `Γ' \ G(𝔸)¹` as weighted integrals over `Γ \ G(𝔸)`.** Let `μ₁` and `s` be as
in `map_normOne_mul_centralPoint`, `Γ'` a discrete subgroup of `G(𝔸)¹` with discrete image `Γ`
in `G(𝔸)`, and `Fg` a measurable function on `G(𝔸)`, left invariant under `Γ`, with
`Fg(z(y) g) = E(y) Fg(g)` for the central points `z(y)`, where `E` is measurable and does not
vanish. Let `θ` be a measurable function on `ℝ^m` with `∫ θ = 1` and
`Φ(g) = Fg(g) θ(Y(g)) / E(Y(g))`, with `Y(g)` the central coordinates of `g`. Then `Φ` is
integrable on `Γ \ G(𝔸)` for the quotient of the Haar measure if and only if `Fg` is integrable
on `Γ' \ G(𝔸)¹` for the quotient of `μ₁`, and the two integrals are equal. -/
theorem integrable_integral_quotient_iff_normOne_of_central
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure]
    (s : (Fin m → ℝ) → AdelicGroupPoints F G)
    (hs : ∀ (y : Fin m → ℝ) (χ : rationalCharacters G), characterLog F G (s y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • (b r : V T)))
    (hCc : ∀ φ : C_c(AdelicGroupPoints F G, ℂ),
      ∫ g, φ g ∂(Measure.haar : Measure (AdelicGroupPoints F G)) =
        ∫ y, ∫ x, φ ((x : AdelicGroupPoints F G) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ)))
    (Γ' : Subgroup (normOneSubgroup F G)) (hΓ' : IsDiscrete (Γ' : Set (normOneSubgroup F G)))
    (hΓ : IsDiscrete ((Γ'.map (normOneSubgroup F G).subtype :
      Subgroup (AdelicGroupPoints F G)) : Set (AdelicGroupPoints F G)))
    {Fg : AdelicGroupPoints F G → ℂ} (hFm : Measurable Fg)
    (hFΓ : ∀ g₀ ∈ Γ'.map (normOneSubgroup F G).subtype, ∀ g, Fg (g₀ * g) = Fg g)
    {E : (Fin m → ℝ) → ℂ} (hEm : Measurable E) (hE0 : ∀ y, E y ≠ 0)
    (hFz : ∀ (y : Fin m → ℝ) (g : AdelicGroupPoints F G),
      Fg (centralPoint hG ha hT f hf b e y * g) = E y * Fg g)
    {θ : (Fin m → ℝ) → ℂ} (hθm : Measurable θ) (hθ1 : ∫ y, θ y = 1) :
    (Integrable (fun q : LeftCosetSpace (Γ'.map (normOneSubgroup F G).subtype) =>
            Fg q.out * (θ (centralCoordinate hG ha hT f hf b e hres q.out) /
              E (centralCoordinate hG ha hT f hf b e hres q.out)))
          (LeftCosetSpace.discreteQuotientMeasure _ hΓ
            (Measure.haar : Measure (AdelicGroupPoints F G))) ↔
        Integrable (fun q : LeftCosetSpace Γ' => Fg (q.out : AdelicGroupPoints F G))
          (LeftCosetSpace.discreteQuotientMeasure Γ' hΓ' μ₁)) ∧
      ∫ q : LeftCosetSpace (Γ'.map (normOneSubgroup F G).subtype),
          Fg q.out * (θ (centralCoordinate hG ha hT f hf b e hres q.out) /
            E (centralCoordinate hG ha hT f hf b e hres q.out))
          ∂(LeftCosetSpace.discreteQuotientMeasure _ hΓ
            (Measure.haar : Measure (AdelicGroupPoints F G))) =
        ∫ q : LeftCosetSpace Γ', Fg (q.out : AdelicGroupPoints F G)
          ∂(LeftCosetSpace.discreteQuotientMeasure Γ' hΓ' μ₁) := by
  have hYm : Measurable (centralCoordinate hG ha hT f hf b e hres) :=
    (continuous_centralCoordinate hG ha hT f hf b e hres).measurable
  refine integrable_integral_quotient_iff_normOne hG ha hT f hf b e hres μ₁ s hs hCc Γ' hΓ' hΓ
    (Φ := fun g => Fg g * (θ (centralCoordinate hG ha hT f hf b e hres g) /
      E (centralCoordinate hG ha hT f hf b e hres g)))
    (Fn := fun n => Fg (n : AdelicGroupPoints F G)) (θ := θ)
    (hFm.mul ((hθm.comp hYm).div (hEm.comp hYm))) ?_ (hFm.comp measurable_subtype_coe) ?_ hθ1 ?_
  · rintro g₀ ⟨n₀, hn₀, rfl⟩ g
    have h1 := centralCoordinate_normOne_mul hG ha hT f hf b e hres n₀ g
    have h2 : Fg ((n₀ : AdelicGroupPoints F G) * g) = Fg g := hFΓ _ ⟨n₀, hn₀, rfl⟩ g
    change Fg ((n₀ : AdelicGroupPoints F G) * g) *
      (θ (centralCoordinate hG ha hT f hf b e hres ((n₀ : AdelicGroupPoints F G) * g)) /
        E (centralCoordinate hG ha hT f hf b e hres ((n₀ : AdelicGroupPoints F G) * g))) = _
    rw [h1, h2]
  · intro g₀ hg₀ n
    exact hFΓ _ ⟨g₀, hg₀, rfl⟩ (n : AdelicGroupPoints F G)
  · intro n y
    rw [centralCoordinate_mul_centralPoint hG ha hT f hf b e hres n y,
      ← (centralPoint_commute hG ha hT f hf b e y (n : AdelicGroupPoints F G)).eq, hFz]
    field_simp [hE0 y]

end Langlands.Global.SplitCentreCoordinates
