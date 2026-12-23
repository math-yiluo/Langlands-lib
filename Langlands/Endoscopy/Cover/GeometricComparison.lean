import Langlands.Endoscopy.Cover.DifferenceCover
import Langlands.Endoscopy.Cover.GaugeLimit
import Langlands.Endoscopy.Cover.RelativeCharacter
import Langlands.Endoscopy.Cover.RootFactor

/-! # Geometric evaluation of the prime comparison in a gauge -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor LocalDuality

universe u

/-- Evaluate the toral comparison using a geometric root lift, for all compatible
pairs of lifts to the endoscopic cover and the auxiliary torus. -/
def CoverDatum.ToralValue {F K : Type u} [Field F] [Field K] [Algebra F K]
    [TopologicalSpace F] [TopologicalSpace K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {J : Type u} [Finite J]
    (D : CoverDatum F K T J) {V : Type u} [Group V]
    (R : GroupExtension (rootsOfUnity 2 ℂ) V (Lie.AffinePoints T.toGrp F))
    (e : V ≃* D.DoubleCover) (ψ : V →* ℂˣ) (y : D.DoubleCover) (v : ℂ) : Prop :=
  (ψ (e.symm y) : ℂ) = v ∧
  ∀ {B Z Y : Type u} [Group B] [Group Z] [Group Y]
    (X : GroupExtension (rootsOfUnity 2 ℂ) B (Lie.AffinePoints T.toGrp F))
    (P : GroupExtension Z Y (Lie.AffinePoints T.toGrp F)) (lam : Z →* ℂˣ)
    (I : Pullback R.rightHom X.rightHom →* ℂˣ) (η₃ : Y →* ℂˣ)
    (μ₁ : Pullback X.rightHom P.rightHom →* ℂˣ),
    IsToralComparison R X P (rootsOfUnity 2 ℂ).subtype lam I ψ η₃ μ₁ →
    ∀ (pin : D.DoubleCover → ℂ), (∀ s t, pin (D.inl s * t) = (s.val : ℂ) * pin t) →
    ∀ ε, IsPrimeOnTorus R X (pin ∘ e) I (rootsOfUnity 2 ℂ).subtype ε ∧
    ∀ b : Pullback X.rightHom P.rightHom, X.rightHom b.val.1 = D.projection y →
      ε * (pin y)⁻¹ * v * (η₃ b.val.2 : ℂ) =
        primeOnTorus R X (pin ∘ e) I ε b.val.1 * (μ₁ b : ℂ)

/-- Lift the χ-data parameter to absolute coordinates and apply the toral
comparison with the classical second factor on the geometric cover. -/
def GeometricComparisonStatement : Prop :=
  DifferenceCoverStatement.{u} → ComparisonRootsStatement.{u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsGalois F K]
    [TopologicalSpace F] [TopologicalSpace K]
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (T U : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) (j : U.toGrp ⟶ H) (f : U ≅ T),
    IsConnectedReductive G → IsConnectedReductive H → IsMaximalTorus i → IsMaximalTorus j →
    ∀ (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U).toGrp →
    let ρ := characterLattice.galoisRepresentation F K T
    let R := rootFinset K i
    let S := R \ rootFinsetFrom K i j f.hom
    ∃ hS : IsGaloisRootSet ρ S,
      let D := CoverDatum.ofRootSet hT hS
      D.CharacterFormulas → ∀ χ, IsChiDatum ρ R χ → IsContinuousChiDatum ρ R χ →
      (∃! θ, D.HasChiCharacter (χ ∘ Subtype.val) θ) ∧
      ∀ (E : Type u) [Field E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
        (P : D.TitsSystem) (A : P.AbsolutePushouts E) (W : Type u) [Group W] [TopologicalSpace W]
        (π : W →ₜ* (E ≃ₐ[F] E)) (q : W →ₜ* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ)
        (M : ordinaryCocycles (torusAction F E T) π →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ))
        (hM : IsOrdinaryTorusLLC (torusAction F E T) π M)
        (hd : BoundedCochainLifting (torusAction F E T) π), A.ComparisonAt π M hM hd q art →
      ∀ (C : D.WeilChoice q) (p : D.Gauge),
        let matchesChi := fun r : ParameterCochain (A.t p) π =>
          ∀ w, restrictDual F K E T (r.val w) = C.chiParameter art p (χ ∘ Subtype.val) w
        (∃! r, matchesChi r) ∧
        ∀ r, matchesChi r → ∀ θ, D.HasChiCharacter (χ ∘ Subtype.val) θ →
        ∀ e, A.IsComparison π M hM hd q art p e →
          let X := torusExtension _ π M hM hd (A.sign p)
          ∃ ψ, HasFiniteParameter X (A.fromUniversal π M hM hd p) r ψ ∧
            (∀ t, ψ.val t = θ.val (e t)) ∧
            ∀ (γH : Lie.AffinePoints U.toGrp F) (a : splitCharacters F K T → Kˣ),
              let δ := pointImage f.hom γH
              let γT := pointValues F K T δ
              IsADatum ρ R a → (∀ α ∈ S, rootValue γT α ≠ 1) →
              (∃ x, IsRootTuple ρ S γT x ∧ ∀ α ∈ S, (x α : K) - (x (-α) : K) = a α) ∧
              ∀ x, IsRootTuple ρ S γT x →
                (∀ α ∈ S, IsSymmetric ρ α → (x α : K) - (x (-α) : K) = a α) →
                (∃! b, D.IsTupleLift δ x b) ∧
                ∀ b, D.IsTupleLift δ x b →
                  D.projection (D.toCover (1, b)) = δ ∧
                  D.ToralValue X e.toMulEquiv ψ.val.toMonoidHom (D.toCover (1, b))
                    (deltaIIOf K i j f.hom a χ γH)

end Langlands.Endoscopy.Cover
