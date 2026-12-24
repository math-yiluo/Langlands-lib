import Langlands.Endoscopy.Cover.DifferenceCover
import Langlands.Endoscopy.Cover.VerticalCharacter
import Langlands.Endoscopy.TransferFactor.ADataChange

/-! # The pinning factor on one fibre of the difference cover -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u

/-- A genuine function supported on the fibre over `δ`, with the prescribed inverse
splitting value at all representatives giving `a` on the symmetric roots. -/
def CoverDatum.HasRootPinning {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {S : Finset (splitCharacters F K T)}
    (D : CoverDatum F K T ↥S) (δ : Lie.AffinePoints T.toGrp F)
    (a : splitCharacters F K T → Kˣ) (v : ℂˣ) (pin : D.DoubleCover → ℂ) : Prop :=
  let ρ := characterLattice.galoisRepresentation F K T
  (∀ z y, pin (D.inl z * y) = ((z : ℂˣ) : ℂ) * pin y) ∧
  (∀ y, D.projection y ≠ δ → pin y = 0) ∧
  ∀ x, IsRootTuple ρ S (pointValues F K T δ) x →
    (∀ α ∈ S, IsSymmetric ρ α → (x α : K) - (x (-α) : K) = a α) →
    ∀ p, D.IsTupleLift δ x p → pin (D.toCover (1, p)) = ((v⁻¹ : ℂˣ) : ℂ)

/-- Descent of the inverse splitting value is characterized by the classical
change of `a`-data. The character comparison holds at every lift of the point. -/
def RootPinningStatement : Prop :=
  ComparisonRootsStatement.{u} → DifferenceCoverStatement.{u} → VerticalCharacterStatement.{u,u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (T U : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) (j : U.toGrp ⟶ H) (f : U ≅ T),
    IsConnectedReductive G → IsConnectedReductive H → IsMaximalTorus i → IsMaximalTorus j →
    ∀ (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U).toGrp →
    let ρ := characterLattice.galoisRepresentation F K T
    let R := rootFinset K i
    let RH := rootFinsetFrom K i j f.hom
    let S := R \ RH
    ∃ hS : IsGaloisRootSet ρ S,
      let D := CoverDatum.ofRootSet hT hS
      ∀ χ, IsChiDatum ρ R χ →
      (∃! θ, D.HasAlgebraicChiCharacter (χ ∘ Subtype.val) θ) ∧
      ∀ (γH : Lie.AffinePoints U.toGrp F) (a : splitCharacters F K T → Kˣ) (v : ℂˣ),
        let δ := pointImage f.hom γH
        IsADatum ρ R a → (∀ α ∈ S, rootValue (pointValues F K T δ) α ≠ 1) →
        (∃! pin, D.HasRootPinning δ a v pin) ∧
        ∀ pin, D.HasRootPinning δ a v pin →
          (∀ b, IsADatum ρ R b → ∀ w, D.HasRootPinning δ b w pin ↔
            w = v * aDataChangeFactor ρ R RH χ a b) ∧
          ∀ θ, D.HasAlgebraicChiCharacter (χ ∘ Subtype.val) θ →
            ∀ y, D.projection y = δ → pin y ≠ 0 ∧
              (pin y)⁻¹ * (θ y : ℂ) = (v : ℂ) * deltaIIOf K i j f.hom a χ γH

end Langlands.Endoscopy.Cover
