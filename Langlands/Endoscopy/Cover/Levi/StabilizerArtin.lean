import Langlands.Endoscopy.Cover.GenuineCorrespondence
import Langlands.Endoscopy.TorusLLC.Basic

/-! # Ordinary torus families for a common finite splitting field -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u v w

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {W : Type w} [Group W] [TopologicalSpace W]
  (q : W →ₜ* Gal(K/F)) (art : Subgroup W → W → Kˣ)

/-- Restriction of Weil elements corresponds to the field norm from `Kᴴ` to `Kᴶ`.
The product uses any set of representatives for the left cosets of `H` in `J`. -/
def IsStabilizerNorm : Prop :=
  ∀ (H J : Subgroup Gal(K/F)), H ≤ J → ∀ U : Finset Gal(K/F),
    ((∀ s ∈ U, s ∈ J) ∧ ∀ t ∈ J, ∃! s, s ∈ U ∧ s⁻¹ * t ∈ H) →
    ∀ v ∈ H.comap q.toMonoidHom, art (J.comap q.toMonoidHom) v =
      ∏ s ∈ U, Units.map (s : K →* K) (art (H.comap q.toMonoidHom) v)

variable [TopologicalSpace F]

/-- Ordinary correspondences on all tori split by `K`, in the finite lattice coordinates. -/
abbrev SplittingCorrespondence :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp →
    ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ)

/-- The ordinary correspondence and naturality in a common splitting field. -/
structure IsSplittingCorrespondence (L : SplittingCorrespondence q) : Prop where
  ordinary : ∀ T hT hs, IsOrdinaryTorusLLC (torusAction F K T) q (L T hT hs)
  natural : ∀ T U hT hU hs hu (f : T ⟶ U), IsNaturalTorusLLC (torusLatticeHom F K f) q
    (L U hU hu) (L T hT hs) (TorusLLC.pointsHom f)

/-- One pair of Weil and reciprocity maps for every signed set. The torus assignment
is independent of the choice of signed set, labels and gauges. -/
structure IsSignedOrdinaryFamily [TopologicalSpace K] (L : SplittingCorrespondence q) : Prop
    extends IsSplittingCorrespondence q L where
  surjective : Function.Surjective q
  norm : IsStabilizerNorm q art
  artin : ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
    (D : CoverDatum F K T R), D.IsArtinFamily q art
  induction : ∀ T hT hs {R : Type v} [Finite R] (D : CoverDatum F K T R),
    D.IsInductionCompatible q art (L T hT hs)

open TransferFactor

/-- The Weil subgroup above `H` maps onto the units of its fixed field inside `K`.
Only its restriction to that subgroup enters the condition. -/
def IsStabilizerSurjective : Prop :=
  ∀ (H : Subgroup Gal(K/F)) (x : Kˣ), (∀ s ∈ H, s (x : K) = x) →
    ∃ v ∈ H.comap q.toMonoidHom, art (H.comap q.toMonoidHom) v = x

/-- The induced-torus test after applying a cocharacter defined over the fixed field.
The same point works for all cocycles and all choices of left coset representatives. -/
def IsOrbitNormalized (L : SplittingCorrespondence q) : Prop :=
  ∀ (H : Subgroup Gal(K/F)) (v : W), v ∈ H.comap q.toMonoidHom →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
      (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
      (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)),
    (∀ s ∈ H, torusAction F K T s ν = ν) →
    ∃ t : Lie.AffinePoints T.toGrp F,
      (∀ (χ : splitCharacters F K T) (U : Finset Gal(K/F)),
        (∀ g, ∃! s, s ∈ U ∧ s⁻¹ * g ∈ H) →
        pointValues F K T t (.ofAdd χ) = ∏ s ∈ U,
          Units.map (s : K →* K) (art (H.comap q.toMonoidHom) v) ^
            latticePairing _ χ (torusAction F K T s ν)) ∧
      ∀ z, L T hT hs z t = AnalyticDual.character _ (z.val v) (.ofAdd ν)

/-- The signed Shapiro product, including the norm-one case, from ordinary
naturality and evaluation on cocharacters over intermediate fields. -/
def SignedInductionStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    [TopologicalSpace F] [TopologicalSpace K]
    {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* Gal(K/F)) (art : Subgroup W → W → Kˣ) (L : SplittingCorrespondence q),
    Function.Surjective q → IsStabilizerSurjective q art →
    IsSplittingCorrespondence q L → IsOrbitNormalized q art L →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
      (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
      {R : Type v} [Finite R] (D : CoverDatum F K T R),
      D.IsInductionCompatible q art (L T hT hs)

end Langlands.Endoscopy.Cover
