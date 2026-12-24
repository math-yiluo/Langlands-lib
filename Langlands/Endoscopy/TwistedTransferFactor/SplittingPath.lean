import Langlands.Endoscopy.TwistedTransferFactor.SplittingAction
import Langlands.Endoscopy.TwistedTransferFactor.TitsAction

/-! # Pointwise construction of the twisted splitting invariant -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "R" => CommAlgCat.of F K

private local instance : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- Pinned section data and the action of the twist on the pinned lifts. -/
structure TwistedPinning (d : GaloisPinningData F K G) (α : G ≅ G) where
  rational : IsRationalSplitting d
  n : d.rootDatum.weylGroup → normalizerPoints d.toSplitPinning.inclusion
  canonical : IsCanonicalTitsSection d.toSplitPinning n
  simple : ∀ a, IsSimpleTitsElement d.toSplitPinning a (d.toSplitPinning.titsNormalizerPoint a).val
  action : TitsAction d.toSplitPinning (rationalPoints.map ((BC).map α.hom))

variable {d : GaloisPinningData F K G} {α : G ≅ G}

/-- A twist-fixed conjugation to the given torus with its transported positive system. -/
structure SplittingFrame (B : TwistedPinning d α) (θ : T ≅ T) (i : T.toGrp ⟶ G)
    (a : splitCharacters F K T → Kˣ) where
  maximal : IsMaximalTorus i
  intertwine : i ≫ α.hom = CommGroupScheme.groupHom θ.hom ≫ i
  h : affinePoints G R
  fixed : affinePointsTarget G α.hom R h = h
  e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T
  conjugates : IsConjugatingIso d i h e
  roots : SplittingAction d θ e
  compatible : ∀ w : d.rootDatum.weylGroup, ∀ j,
    (B.action.weyl w).val.indexEquiv (roots.perm j) = roots.perm (w.val.indexEquiv j)
  data : IsADatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) a
  invariant : roots.Invariant a

variable {B : TwistedPinning d α} {θ : T ≅ T} {i : T.toGrp ⟶ G}
  {a : splitCharacters F K T → Kˣ}

/-- The Weyl label and the torus coordinate of `h_X⁻¹ σ(h_Y)` in the pinned normalizer. -/
structure SplittingPath (X Y : SplittingFrame B θ i a) (σ : K ≃ₐ[F] K) where
  w : d.rootDatum.weylGroup
  t : rationalPoints d.toSplitPinning.torus.toGrp
  coset : X.h⁻¹ * (σ • Y.h) = basePoints F K G (B.n w).val * Splitting.embed d t

namespace SplittingPath

variable {X Y : SplittingFrame B θ i a} {σ : K ≃ₐ[F] K}

/-- The transported inversion product for the Weyl label. -/
def x (P : SplittingPath X Y σ) : Points K T :=
  SplittingAction.product d X.e a (fun j => d.toSplitPinning.base.IsPos j ∧
    ¬ d.toSplitPinning.base.IsPos ((P.w⁻¹).val.indexEquiv j))

/-- The torus point given by the inversion product and the torus coordinate of the path. -/
def value (P : SplittingPath X Y σ) : Points K T :=
  P.x * basePoints F K T.toGrp (rationalPoints.map (CommGroupScheme.groupHom X.e.hom)
    (rationalPoints.map (CommGroupScheme.groupHom
      (normalizingAut d.toSplitPinning.inclusion (B.n P.w)).hom) P.t⁻¹))

/-- The ambient expression of the splitting formula for a path. -/
def Represents (P : SplittingPath X Y σ) (z : Points K T) : Prop :=
  affinePointsTarget T.toGrp i R z = affinePointsTarget T.toGrp i R P.x * X.h *
    basePoints F K G (B.n P.w).val * (σ • Y.h)⁻¹

end SplittingPath

def SplittingPathStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    {X Y : SplittingFrame B θ i a} {σ : K ≃ₐ[F] K} (P : SplittingPath X Y σ),
    B.action.weyl P.w = P.w ∧
    affinePointsTarget G α.hom (CommAlgCat.of F K) (basePoints F K G (B.n P.w).val) =
      basePoints F K G (B.n P.w).val ∧
    onPoints K θ.hom P.x = P.x ∧ onPoints K θ.hom P.value = P.value ∧
    ∀ z, P.Represents z ↔ z = P.value

end Langlands.Endoscopy.TwistedTransferFactor
