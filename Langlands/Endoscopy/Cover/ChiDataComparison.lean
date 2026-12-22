import Langlands.Endoscopy.Cover.CanonicalEmbedding
import Langlands.Endoscopy.Cover.GenuineCorrespondence

/-! # The Langlands–Shelstad embedding as the twist by a genuine character -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

section

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v} [Fintype I]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {i : T.toGrp ⟶ G}
  {D : CoverDatum F K T ↥(rootFinset K i)} (C : D.TitsSystem)
  (P : SplitPairing F K T I) (b : P.Base)
  {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
  (art : Subgroup W → W → Kˣ) (L : MatrixLGroup W) (j : SplitDual F K T →* ComplexGL L.n)
  (x : I → Multiplicative ℂ →* ComplexGL L.n) (s : W → ComplexGL L.n)
  (p : D.Gauge) (f : weilPullback (C.cocycle p) q →ₜ* L.group)

/-- Maps out of the ordinary torus L-group in the Weil form. -/
abbrev TorusLHom (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  ↥(weilPullback (1 : TwoCocycle (torusAction F K T)) q) →ₜ* L.group

/-- Twist the canonical map by the parameter of the genuine character. The class
condition applies to every correspondence with the stated χ-data normalization. -/
def IsChiTwist (χ : splitCharacters F K T → Kˣ → ℂˣ) (θ : GenuineCharacter D.inl)
    (A : D.WeilChoice q) (ξ : TorusLHom q L T) : Prop :=
  D.HasChiCharacter (χ ∘ Subtype.val) θ ∧ Function.Injective ξ ∧
  ∃ φ : ParameterLift (C.cocycle p) q,
    (∀ w, (φ.val w).left = A.chiParameter art p (χ ∘ Subtype.val) w) ∧
    (∀ M E, C.IsCorrespondence q art M E → E p θ = Quot.mk _ φ) ∧
    ∃ e, ParameterTwist (C.cocycle p) q φ e ∧ ∀ y, ξ y = f (e y)

/-- A classical embedding with matrix part `c` on the Weil section, on the full L-group. -/
def HasWeilMatrix (ξ : TorusLHom q L T) (c : W → ComplexGL L.n) : Prop :=
  ∀ t w, (ξ (weilPoint 1 q t w)).val = (j (AnalyticDual.character _ t) * c w, w)

/-- For fixed representatives, change the genuine character by pullback and the
L-embedding by left multiplication by the corresponding dual torus cocycle. -/
def ChiChange (χ χ' : splitCharacters F K T → Kˣ → ℂˣ)
    (θ θ' : GenuineCharacter D.inl) (A : D.WeilChoice q) (ξ ξ' : TorusLHom q L T) : Prop :=
  let ζ := (χ' / χ) ∘ (Subtype.val : ↥(rootFinset K i) → _)
  D.IsZeta ζ ∧ D.IsContinuous ζ ∧
  ∃ (δ : Lie.AffinePoints T.toGrp F →ₜ* ℂˣ) (z : ordinaryCocycles (torusAction F K T) q),
    D.HasZetaCharacter ζ δ ∧ (∀ w, z.val w = A.product art ζ w) ∧
    (∀ M, IsOrdinaryTorusLLC (torusAction F K T) q M → D.IsInductionCompatible q art M → M z = δ) ∧
    (∀ y, θ'.val y = θ.val y * δ (D.projection y)) ∧
    ∀ t w, (ξ' (weilPoint 1 q t w)).val =
      (j (AnalyticDual.character _ (z.val w)), (1 : W)) * (ξ (weilPoint 1 q t w)).val

/-- Both directions of the comparison, independence of representatives up to
conjugacy, and the simultaneous change of χ-data on the two sides. -/
def ChiComparisonLaw : Prop :=
  let ρ := characterLattice.galoisRepresentation F K T
  let good := fun χ => IsChiDatum ρ (rootFinset K i) χ ∧ IsContinuousChiDatum ρ (rootFinset K i) χ
  let classicalMap := fun χ => IsChiEmbedding L.group P b ρ (torusAction F K T) q.toMonoidHom
    (weilChi q art χ) j x s
  let twist := IsChiTwist C q art L p f
  Nonempty (D.WeilChoice q) ∧
  ∀ χ, good χ → (∃! θ, D.HasChiCharacter (χ ∘ Subtype.val) θ) ∧
    ∀ θ, D.HasChiCharacter (χ ∘ Subtype.val) θ →
    (∀ A, ∃! ξ, twist χ θ A ξ) ∧
    (∀ A ξ, twist χ θ A ξ → ∃ c, classicalMap χ c ∧ HasWeilMatrix q L j ξ c) ∧
    (∀ c, classicalMap χ c → ∃ A ξ, twist χ θ A ξ ∧ HasWeilMatrix q L j ξ c) ∧
    (∀ A B ξ ξ', twist χ θ A ξ → twist χ θ B ξ' → ∃ h : SplitDual F K T,
      ∀ y, (ξ' y).val = (j h, (1 : W)) * (ξ y).val * (j h, (1 : W))⁻¹) ∧
    ∀ χ', good χ' → ∀ θ' A ξ ξ', twist χ θ A ξ → twist χ' θ' A ξ' →
      ChiChange q art L j χ χ' θ θ' A ξ ξ'

end

/-- The comparison of LS §2.6 with Kaletha (4.1.1) and the effect of LS §2.6.3. -/
def ChiDataComparisonStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [CharZero F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (hG : IsConnectedReductive G) (hi : IsMaximalTorus i) (_ : IsTorus T.toGrp)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (I : Type v) [Fintype I] (P : SplitPairing F K T I) [P.IsReduced]
    (_ : IsSplitPairingOf i P) (b : P.Base)
    (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (_ : Function.Surjective q) (art : Subgroup W → W → Kˣ)
    (L : MatrixLGroup W) (j : SplitDual F K T →* ComplexGL L.n)
    (x : I → Multiplicative ℂ →* ComplexGL L.n) (s : W → ComplexGL L.n),
    let D := CoverDatum.ofRoots hG hi hT
    D.IsArtinFamily q art → IsPinnedRealization P b q L j x s → ∀ C : D.TitsSystem,
      (∃ p f, IsCanonicalEmbedding C P b q L j x s p f) ∧
      ∀ p f, IsCanonicalEmbedding C P b q L j x s p f → ChiComparisonLaw C P b q art L j x s p f

end Langlands.Endoscopy.Cover
