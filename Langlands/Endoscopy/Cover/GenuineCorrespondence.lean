import Langlands.Endoscopy.Cover.AdmissibleCharacter
import Langlands.Endoscopy.Cover.ChiParameter

/-! # Genuine characters and Weil parameters of the double cover -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open scoped Classical CategoryTheory.MonObj

universe u v w

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R) {W : Type w} [Group W] [TopologicalSpace W]
  (q : W →ₜ* (K ≃ₐ[F] K)) [TopologicalSpace F] [TopologicalSpace K]
  (art : Subgroup W → W → Kˣ)
  (L : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ))

/-- Ordinary one-dimensional parameters on the pair stabilizer. The action on
`ℂˣ` is inversion for an element interchanging the two indices. -/
def IsPairParameter (a : R) (c : W → ℂˣ) : Prop :=
  ContinuousOn c (D.weilPairFix q a : Set W) ∧
  ∀ u ∈ D.weilPairFix q a, ∀ v ∈ D.weilPairFix q a,
    c (u * v) = c u * (if u ∈ D.weilFix q a then c v else (c v)⁻¹)

/-- Ordinary torus LLC normalization on pullback from an induced torus. Use
local reciprocity on `W_a`, Shapiro induction from `W_{±a}` and the dual of
the orbit map. This hypothesis concerns ordinary characters only. -/
def IsInductionCompatible : Prop :=
  ∀ (a : R) (c : W → ℂˣ), D.IsPairParameter q a c →
    ∀ (f : D.fieldUnits a →ₜ* ℂˣ),
    (∀ v ∈ D.weilFix q a, ∃ x : D.fieldUnits a,
      x.val = art (D.weilFix q a) v ∧ c v = f x) →
    (D.Symmetric a → ∀ x : D.fieldUnits a, x.val ∈ D.pairUnits a → f x = 1) →
    ∀ S : Finset W, IsRightTransversalIn (D.weilPairFix q a) Set.univ S →
    ∃ z : ordinaryCocycles (torusAction F K T) q,
      (∀ w, AnalyticDual.character _ (z.val w) =
        ∏ t ∈ S, tensorPoint (latticePairing _) (c (cosetCocycle (D.weilPairFix q a) S t w))
          (D.label (D.act (q t)⁻¹ a))) ∧
      ∀ t (x : D.fieldUnits a), D.orbitMap a x.val = D.value a t → L z t = f x

/-- The ordinary parameter formula of Lemma 3.4.4. -/
def ZetaCompatibility : Prop :=
  ∀ ζ, D.IsZeta ζ → D.IsContinuous ζ → ∀ A : D.WeilChoice q,
    ∃ z : ordinaryCocycles (torusAction F K T) q,
      (∀ w, z.val w = A.product art ζ w) ∧ D.HasZetaCharacter ζ (L z)

variable {D} (P : D.TitsSystem)

/-- The normalization at every choice of χ-data, equivariance for ordinary
characters, products of genuine characters, and compatibility with transitions. -/
def TitsSystem.IsCorrespondence
    (E : ∀ p, GenuineCharacter D.inl ≃ ParameterClasses (P.cocycle p) q) : Prop :=
  (∀ p χ, D.IsChi χ → D.IsContinuous χ → ∀ θ, D.HasChiCharacter χ θ →
    ∀ A : D.WeilChoice q, ∃ φ : ParameterLift (P.cocycle p) q,
      (∀ w, (φ.val w).left = A.chiParameter art p χ w) ∧ E p θ = Quot.mk _ φ) ∧
  (∀ p θ (φ : ParameterLift (P.cocycle p) q), E p θ = Quot.mk _ φ →
    ∀ z : ordinaryCocycles (torusAction F K T) q,
    ∃ (θ' : GenuineCharacter D.inl) (ψ : ParameterLift (P.cocycle p) q),
      (∀ y, θ'.val y = θ.val y * L z (D.projection y)) ∧
      (∀ w, (ψ.val w).left = (φ.val w).left * z.val w) ∧ E p θ' = Quot.mk _ ψ) ∧
  (∀ p θ θ' (φ ψ : ParameterLift (P.cocycle p) q),
    E p θ = Quot.mk _ φ → E p θ' = Quot.mk _ ψ →
    ∃ z : ordinaryCocycles (torusAction F K T) q,
      (∀ w, z.val w = (φ.val w).left * (ψ.val w).left) ∧
      ∀ y, L z (D.projection y) = θ.val y * θ'.val y) ∧
  (∀ p r θ (φ : ParameterLift (P.cocycle p) q), E p θ = Quot.mk _ φ →
    ∃ ψ : ParameterLift (P.cocycle r) q,
      (∀ w, ψ.val w = P.transition p r (φ.val w)) ∧ E r θ = Quot.mk _ ψ)

end CoverDatum

/-- Kaletha, Theorem 3.4.3 and Lemma 3.4.4 under ordinary torus LLC and
its induction normalization. The existence of continuous χ-data is unconditional. -/
def GenuineCorrespondenceStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [CharZero F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus T.toGrp)
    (_ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (R : Type v) [Finite R] (D : CoverDatum F K T R),
    (∃ χ, D.IsChi χ ∧ D.IsContinuous χ) ∧
    ∀ (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (q : W →ₜ* (K ≃ₐ[F] K)) (_ : Function.Surjective q)
      (art : Subgroup W → W → Kˣ) (_ : D.IsArtinFamily q art)
      (L : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ))
      (_ : IsOrdinaryTorusLLC (torusAction F K T) q L) (_ : D.IsInductionCompatible q art L),
      D.ZetaCompatibility q art L ∧ ∀ P : D.TitsSystem,
        ∃! E, P.IsCorrespondence q art L E

end Langlands.Endoscopy.Cover
