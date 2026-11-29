import Langlands.Global.LocalWavePacketMainTermFamilyStatement

/-! # The wall relation of the inner products in Lapid's main term

Lapid 2011, §8, p.328, after Arthur 1982, §§1–2: the first clause of
`WavePacketMainTermFamilyStatement`, the compatibility of the inner products
`(M(t, λ)φ(λ), M(t', λ')φ'(λ'))_S` of the main term along a wall, stated on its own.

* `WavePacketMainTermWallStatement`: the hypotheses of `WavePacketMainTermFamilyStatement`
  imply its first clause. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Filter
open scoped CategoryTheory.MonObj TensorProduct Topology Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

/-- **The wall relation of the main-term inner products** (Lapid 2011, §8, p.328, after
Arthur 1982, §§1–2). In the setting and with the hypotheses of
`WavePacketMainTermFamilyStatement`, and with the same inner products
`F^{e,β}_{S,t,t'}(λ, λ') = ∑_{a,a'} coeffS_{S,t,j,a}(λ) conj(coeffS'_{S,t',j',a'}(λ'))
(ψS_{S,t,j,a}, ψS'_{S,t',j',a'})_S` (`innerS`): let `(ws, cs)` present an element
`s ∈ Ω(S, S₂)` fixing pointwise the hyperplane `⟨μ, α^∨⟩ = 0` of `𝔞_S^*` for a simple root
`α ∉ S`, and let `t₂`, `t₂'` be representatives with `t₂ = s t` and `t₂' = s t'` on
parameters. If `λ = i x ∈ DMS` and `λ' = i x' ∈ DMS'` are imaginary with
`⟨tλ + t'λ̄', α^∨⟩ = 0`, then `F^{e,β}_{S,t,t'}(λ, λ') = F^{s e,β}_{S₂,t₂,t₂'}(λ, λ')` for
all coordinates `e` of `𝔞_S^*` and weights `β` with `∫ β = 1`, where `s e` are the transported
coordinates of `𝔞_{S₂}^*`. This is clause 1 of `WavePacketMainTermFamilyStatement`, with the
same binders. -/
def WavePacketMainTermWallStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i),
    IsGenericCocharacter i ν →
  ∀ (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
  ∀ (hK : ∀ S : StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
    (D : RelativeRootReflectionData i),
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth), IsClosedSubgroup rho →
  ∀ (π : ∀ S : StandardIndex hG hi ν,
      Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots),
    (∀ S : StandardIndex hG hi ν,
      Standard.leviToParabolic i ν S.roots ≫ π S = 𝟙 (Standard.leviScheme i ν S.roots)) →
  ∀ (μM : ∀ S : StandardIndex hG hi ν,
      Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))),
    (∀ S : StandardIndex hG hi ν, (μM S).IsHaarMeasure ∧
      IsIwasawaCompatibleMeasure K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
        (Standard.unipotentToParabolic i ν S.roots) (Standard.leviToParabolic i ν S.roots)
        (μM S)) →
  ∀ (J J' : StandardIndex hG hi ν)
    (π' : Standard.parabolicScheme i ν J'.roots ⟶ Standard.leviScheme i ν J'.roots),
    Standard.leviToParabolic i ν J'.roots ≫ π' = 𝟙 (Standard.leviScheme i ν J'.roots) →
  ∀ (μM' : Measure (AdelicGroupPoints F (Standard.leviScheme i ν J'.roots)))
    [μM'.IsHaarMeasure],
    IsIwasawaCompatibleMeasure K (hK J').isCompact (Standard.parabolicHom i ν J'.roots)
      (Standard.unipotentToParabolic i ν J'.roots) (Standard.leviToParabolic i ν J'.roots) μM' →
  ∀ (k q : ℕ) (v : Fin k → Fin q → AdelicGroupPoints F G → ℂ)
    (b : Fin k → Fin q → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ),
    (∀ j l, IsSquareIntegrableInducedForm K (hK J).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν J.roots) (Standard.unipotentToParabolic i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) (v j l)) →
    (∀ j l, IsMeromorphicInCoordinatesOn (b j l) Set.univ) →
  ∀ (k' q' : ℕ) (v' : Fin k' → Fin q' → AdelicGroupPoints F G → ℂ)
    (b' : Fin k' → Fin q' → ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots) →
      ℂ),
    (∀ j l, IsSquareIntegrableInducedForm K (hK J').isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν J'.roots) (Standard.unipotentToParabolic i ν J'.roots)
      (Standard.leviToParabolic i ν J'.roots) (v' j l)) →
    (∀ j l, IsMeromorphicInCoordinatesOn (b' j l) Set.univ) →
  ∀ (Ω : Type) [Fintype Ω] (w : Ω → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
    (cw : Ω → (Standard.leviScheme i ν J'.roots ⟶ Standard.leviScheme i ν J.roots)),
    (∀ t, IsWeylConjugation (Standard.parabolicHom i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) (Standard.parabolicHom i ν J'.roots)
      (Standard.leviToParabolic i ν J'.roots) (w t) (cw t)) →
  ∀ (mψ : ℕ) (ψ : Ω → Fin k → Fin mψ → AdelicGroupPoints F G → ℂ)
    (coeff : Ω → Fin k → Fin mψ →
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ)
    (DM : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
    (∀ t j a, IsSquareIntegrableInducedForm K (hK J').isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν J'.roots) (Standard.unipotentToParabolic i ν J'.roots)
      (Standard.leviToParabolic i ν J'.roots) (ψ t j a)) →
    (∀ t j a, IsMeromorphicInCoordinatesOn (coeff t j a) DM) →
    (∀ t j, ∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      ∑ l, b j l lam * (hK J).intertwiningOperator (hK J')
          (Standard.unipotentToParabolic i ν J.roots) (Standard.leviToParabolic i ν J.roots)
          (Standard.unipotentToParabolic i ν J'.roots) (cw t) π' (w t) (v j l) lam g =
        ∑ a, coeff t j a lam * ψ t j a g) →
  ∀ (ΩS : StandardIndex hG hi ν → Type) [∀ S : StandardIndex hG hi ν, Fintype (ΩS S)]
    (wS : ∀ S : StandardIndex hG hi ν, ΩS S → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
    (cwS : ∀ S : StandardIndex hG hi ν, ΩS S →
      (Standard.leviScheme i ν S.roots ⟶ Standard.leviScheme i ν J.roots)),
    (∀ (S : StandardIndex hG hi ν) t, IsWeylConjugation (Standard.parabolicHom i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) (Standard.parabolicHom i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (wS S t) (cwS S t)) →
  ∀ (mS : ℕ) (ψS : ∀ S : StandardIndex hG hi ν, ΩS S → Fin k → Fin mS →
      AdelicGroupPoints F G → ℂ)
    (coeffS : ∀ S : StandardIndex hG hi ν, ΩS S → Fin k → Fin mS →
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ)
    (DMS : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
    (∀ (S : StandardIndex hG hi ν) t j a,
      IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (ψS S t j a)) →
    (∀ (S : StandardIndex hG hi ν) t j a, IsMeromorphicInCoordinatesOn (coeffS S t j a) DMS) →
    (∀ (S : StandardIndex hG hi ν) t j, ∃ R : ℝ,
      ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      ∑ l, b j l lam * (hK J).intertwiningOperator (hK S)
          (Standard.unipotentToParabolic i ν J.roots)
          (Standard.leviToParabolic i ν J.roots) (Standard.unipotentToParabolic i ν S.roots)
          (cwS S t) (π S) (wS S t) (v j l) lam g =
        ∑ a, coeffS S t j a lam * ψS S t j a g) →
  ∀ (ΩS' : StandardIndex hG hi ν → Type) [∀ S : StandardIndex hG hi ν, Fintype (ΩS' S)]
    (wS' : ∀ S : StandardIndex hG hi ν, ΩS' S → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
    (cwS' : ∀ S : StandardIndex hG hi ν, ΩS' S →
      (Standard.leviScheme i ν S.roots ⟶ Standard.leviScheme i ν J'.roots)),
    (∀ (S : StandardIndex hG hi ν) t, IsWeylConjugation (Standard.parabolicHom i ν J'.roots)
      (Standard.leviToParabolic i ν J'.roots) (Standard.parabolicHom i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (wS' S t) (cwS' S t)) →
  ∀ (mS' : ℕ) (ψS' : ∀ S : StandardIndex hG hi ν, ΩS' S → Fin k' → Fin mS' →
      AdelicGroupPoints F G → ℂ)
    (coeffS' : ∀ S : StandardIndex hG hi ν, ΩS' S → Fin k' → Fin mS' →
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots) → ℂ)
    (DMS' : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots))),
    (∀ (S : StandardIndex hG hi ν) t j a,
      IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (ψS' S t j a)) →
    (∀ (S : StandardIndex hG hi ν) t j a, IsMeromorphicInCoordinatesOn (coeffS' S t j a) DMS') →
    (∀ (S : StandardIndex hG hi ν) t j, ∃ R : ℝ,
      ∀ lam, IsStandardRegularParameter D J'.roots R lam → ∀ g,
      ∑ l, b' j l lam * (hK J').intertwiningOperator (hK S)
          (Standard.unipotentToParabolic i ν J'.roots)
          (Standard.leviToParabolic i ν J'.roots) (Standard.unipotentToParabolic i ν S.roots)
          (cwS' S t) (π S) (wS' S t) (v' j l) lam g =
        ∑ a, coeffS' S t j a lam * ψS' S t j a g) →
  let innerS (S : StandardIndex hG hi ν) (t : ΩS S) (t' : ΩS' S) (j : Fin k) (j' : Fin k') (n : ℕ)
      (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
      (β : (Fin n → ℝ) → ℝ)
      (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))
      (lam' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots)) : ℂ :=
    ∑ a, ∑ a', coeffS S t j a lam * (starRingEnd ℂ) (coeffS' S t' j' a' lam') *
      inducedInnerProduct K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) (μM S) e β (ψS S t j a) (ψS' S t' j' a')
  (∀ (S S₂ : StandardIndex hG hi ν) (t : ΩS S) (t₂ : ΩS S₂) (t' : ΩS' S) (t₂' : ΩS' S₂)
      (ws : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
      (cs : Standard.leviScheme i ν S₂.roots ⟶ Standard.leviScheme i ν S.roots),
      IsWeylConjugation (Standard.parabolicHom i ν S.roots) (Standard.leviToParabolic i ν S.roots)
        (Standard.parabolicHom i ν S₂.roots) (Standard.leviToParabolic i ν S₂.roots) ws cs →
    ∀ α ∈ simpleFinset ν hG hi \ S.1,
      (∀ mu : RealCharacterParameter F (Standard.parabolicScheme i ν S.roots),
        pair T (restrictToTorus F i ν S.roots mu) (corootVector D α) = 0 →
          restrictToTorus F i ν S₂.roots
              (realWeylParameter (Standard.leviToParabolic i ν S.roots) cs (π S₂) mu) =
            restrictToTorus F i ν S.roots mu) →
      weylParameter (Standard.leviToParabolic i ν J.roots) (cwS S₂ t₂) (π S₂) =
        weylParameter (Standard.leviToParabolic i ν S.roots) cs (π S₂) ∘ₗ
          weylParameter (Standard.leviToParabolic i ν J.roots) (cwS S t) (π S) →
      weylParameter (Standard.leviToParabolic i ν J'.roots) (cwS' S₂ t₂') (π S₂) =
        weylParameter (Standard.leviToParabolic i ν S.roots) cs (π S₂) ∘ₗ
          weylParameter (Standard.leviToParabolic i ν J'.roots) (cwS' S t') (π S) →
    ∀ (x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots))
      (x' : RealCharacterParameter F (Standard.parabolicScheme i ν J'.roots)),
      imaginaryParameter F _ x ∈ DMS → imaginaryParameter F _ x' ∈ DMS' →
      complexParameterPairing F _
          (weylParameter (Standard.leviToParabolic i ν J.roots) (cwS S t) (π S)
              (imaginaryParameter F _ x) +
            weylParameter (Standard.leviToParabolic i ν J'.roots) (cwS' S t') (π S)
              (parameterConj F _ (imaginaryParameter F _ x')))
          (toCharacterDual F i ν S.roots (corootVector D α)) = 0 →
    ∀ (j : Fin k) (j' : Fin k') {n : ℕ}
      (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
      (e₂ : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S₂.roots)),
      (∀ y, e₂ y = realWeylParameter (Standard.leviToParabolic i ν S.roots) cs (π S₂) (e y)) →
    ∀ β : (Fin n → ℝ) → ℝ, Continuous β → HasCompactSupport β → ∫ y, β y = 1 →
      innerS S t t' j j' n e β (imaginaryParameter F _ x) (imaginaryParameter F _ x') =
        innerS S₂ t₂ t₂' j j' n e₂ β (imaginaryParameter F _ x) (imaginaryParameter F _ x'))

end Langlands.Global
