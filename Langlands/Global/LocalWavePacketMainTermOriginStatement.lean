import Langlands.Global.LocalWavePacketMainTermFamilyStatement

/-! # The value at the origin of the `(G, M)`-family of Lapid's main terms

Lapid 2011, §8, p.328, after Arthur 1982, §§1–2: in the setting of
`WavePacketMainTermFamilyStatement`, the inner product of the expansions of
`M(t₀, λ)φ(λ)` and `M(t', wλ)φ'(wλ)` in `A^2_P`, for `t₀` the identity of `Ω(P, P)` and `t'` the
inverse of `w ∈ Ω(P, P')`, is at imaginary `λ` the inner product
`(M(w, λ)φ(λ), φ'(wλ))_{P'}` of the right side of Lapid's formula (4).

* `WavePacketMainTermOriginStatement`: the second clause of `WavePacketMainTermFamilyStatement`,
  with the same hypotheses. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Filter
open scoped CategoryTheory.MonObj TensorProduct Topology Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

/-- **Lapid 2011, §8, p.328 (after Arthur 1982, §§1–2): the value of the `(G, M)`-family of the
main terms at the origin.** The hypotheses, and the sums `innerS`, are those of
`WavePacketMainTermFamilyStatement`. Let `t₀` represent the identity of `Ω(P, P)`
(`weylParameter` of `cwS J t₀` is the identity), `w = w tw` represent an element of
`Ω(P, P')` and `t'` its inverse in `Ω(P', P)` on parameters, and let `λ = i x` be imaginary with
`λ ∈ DM`, `λ ∈ DMS` and `wλ ∈ DMS'`. Then, for coordinates `e` of `𝔞_P^*`, the transported
coordinates `e₂ = w e` of `𝔞_{P'}^*` and a weight `β` with `∫ β = 1`,
`∑_{a,a'} coeffS_{P,t₀,j,a}(λ) conj(coeffS'_{P,t',j',a'}(wλ)) (ψS_{P,t₀,j,a}, ψS'_{P,t',j',a'})_P =
∑_a ∑_{l'} coeff_{w,j,a}(λ) conj(b'_{j',l'}(wλ)) (ψ_{w,j,a}, v'_{j',l'})_{P'}`, the inner product on
`P'` taken for `μM'`, `e₂` and `β`. This is the second clause of
`WavePacketMainTermFamilyStatement`: on the imaginary axis it says
`(φ(λ), M(t', wλ)φ'(wλ))_P = (M(w, λ)φ(λ), φ'(wλ))_{P'}`. -/
def WavePacketMainTermOriginStatement : Prop :=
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
  (∀ (t₀ : ΩS J) (tw : Ω) (t' : ΩS' J),
      weylParameter (Standard.leviToParabolic i ν J.roots) (cwS J t₀) (π J) = LinearMap.id →
      weylParameter (Standard.leviToParabolic i ν J'.roots) (cwS' J t') (π J) ∘ₗ
          weylParameter (Standard.leviToParabolic i ν J.roots) (cw tw) π' = LinearMap.id →
    ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
      imaginaryParameter F _ x ∈ DM → imaginaryParameter F _ x ∈ DMS →
      weylParameter (Standard.leviToParabolic i ν J.roots) (cw tw) π'
          (imaginaryParameter F _ x) ∈ DMS' →
    ∀ (j : Fin k) (j' : Fin k') {n : ℕ}
      (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J.roots))
      (e₂ : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J'.roots)),
      (∀ y, e₂ y = realWeylParameter (Standard.leviToParabolic i ν J.roots) (cw tw) π' (e y)) →
    ∀ β : (Fin n → ℝ) → ℝ, Continuous β → HasCompactSupport β → ∫ y, β y = 1 →
      innerS J t₀ t' j j' n e β (imaginaryParameter F _ x)
          (weylParameter (Standard.leviToParabolic i ν J.roots) (cw tw) π'
            (imaginaryParameter F _ x)) =
        ∑ a, ∑ l', coeff tw j a (imaginaryParameter F _ x) *
          (starRingEnd ℂ) (b' j' l' (weylParameter (Standard.leviToParabolic i ν J.roots)
            (cw tw) π' (imaginaryParameter F _ x))) *
          inducedInnerProduct K (hK J').isCompact (Standard.parabolicHom i ν J'.roots)
            (Standard.leviToParabolic i ν J'.roots) μM' e₂ β (ψ tw j a) (v' j' l'))

end Langlands.Global
