import Langlands.Endoscopy.Rigid.Global.Localization

/-! # Independence of localization from the localizing map

The implication in Kaletha, *Global rigid inner forms*, §3.6, after (3.20),
with the local vanishing of Proposition 3.4.5 as its cohomological hypothesis.
-/

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois

universe u w w'

/-- Vanishing of continuous `H¹(Γ_v,P)` in global geometric coordinates. -/
def LocalBandH1Vanishes {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F) : Prop :=
  ∀ c : Gal(AlgebraicClosure (Completion v)/Completion v) → P ι (AlgebraicClosure F),
    Continuous c → (∀ σ τ, c (σ * τ) = c σ * decomp ι v σ • c τ) →
    ∃ p : P ι (AlgebraicClosure F), ∀ σ, c σ = p⁻¹ * decomp ι v σ • p

/-- Under local vanishing the choices in (3.20) are band-conjugate and induce
identical maps on classes and on cocycles modulo changes by the local subgroup. -/
def LocalizationIndependence : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {v : Place F}, LocalBandH1Vanishes ι v →
    ∀ {E : PExtension ι} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
      (L L' : LocalizingMap v E W),
      BandConjugate L L' ∧
        ∀ {G : Type w} [Group G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G]
          {H : Type w'} [Group H]
          [MulDistribMulAction Gal(AlgebraicClosure (Completion v)/Completion v) H]
          {Z : Subgroup G} {D : Subgroup H} (f : CoefficientMap ι v Z D),
          (∀ z, localizationModCenter L f z = localizationModCenter L' f z) ∧
            localization L f = localization L' f

end Langlands.Endoscopy.Rigid.Global
