import Langlands.Endoscopy.TransferFactor.TorusLocalization
import Langlands.Endoscopy.TransferFactor.AdelicFactor
import Langlands.Endoscopy.TransferFactor.DeltaIIITwo

/-! # Products of the splitting and Weil pairing terms of LS §6.4 -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u w

variable {F : Type} [Field F] [NumberField F]

/-- The first term computed from the local images of one global splitting
invariant and one fixed dual element on the simply connected preimage torus. -/
def IsDeltaIFamily {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (i : Embeddings F)
    (κ : fixedDual (geometricAction F a.scTorus)) (d : Places F → ℂˣ) : Prop :=
  ∃ (s : GaloisPinningData F (AlgebraicClosure F) a.cover)
    (b : splitCharacters F (AlgebraicClosure F) a.torus → (AlgebraicClosure F)ˣ)
    (c : TorusH1 F (AlgebraicClosure F) a.scTorus),
    IsGlobalSplittingInvariant a s b c ∧
    ∀ v, PairsAt a.scTorus i κ v (localizeTorusH1 a.scTorus v (i v) c) (d v)

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))

abbrev DualPoints := Multiplicative (cocharacterLattice
  ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj T)) →* ℂˣ

/-- Weil groups and their maps, with the geometric cocharacter lattice used at
all places. The pairings are those of LS §3.5 on the local torus points. -/
structure WeilPairings where
  W : Type u
  Wv : Places F → Type w
  [group : Group W]
  [groups : ∀ v, Group (Wv v)]
  q : W →* Gal(AlgebraicClosure F/F)
  loc : ∀ v, Wv v →* W
  pair : ∀ v, (Wv v → DualPoints T) →
    Abelianization (Lie.AffinePoints T.toGrp (Completion F v)) →* ℂˣ
  pairing : ∀ v, IsTorusPairing (q.comp (loc v)) (geometricAction F T) (pair v)

attribute [instance] WeilPairings.group WeilPairings.groups

variable {T} (P : WeilPairings.{u,w} T)

/-- A restricted tensor character of `T(F) ∖ T(𝔸)` attached to a global
cocycle. The tensor identity is on all adelic points. -/
def WeilPairings.Automorphic (c : P.W → DualPoints T) : Prop :=
  IsDualCocycle P.q (geometricAction F T) c ∧
  ∃ χ : AdelicGroupPoints F T.toGrp →* ℂˣ,
    (∀ t, χ (diagonal F T.toGrp t) = 1) ∧
    ∀ x : AdelicGroupPoints F T.toGrp,
      HasFiniteProduct (fun v => P.pair v (c ∘ P.loc v)
        (Abelianization.of (Lie.affineMap T.toGrp (placeProjection F v) x))) (χ x)

/-- Local representatives may differ from the restricted representative by
a coboundary. The value is the pairing in `IsDeltaIIITwoValue`. -/
def IsDeltaTwoFamily (t : Lie.AffinePoints T.toGrp F) (d : Places F → ℂˣ) : Prop :=
  ∃ c, P.Automorphic c ∧ ∀ v,
    ∃ (a : P.Wv v → DualPoints T) (b : DualPoints T),
      a = (c ∘ P.loc v) * (fun w => dualAct (P.q.comp (P.loc v)) (geometricAction F T) w b * b⁻¹) ∧
      d v = P.pair v a (Abelianization.of
        (Lie.affineMap T.toGrp (Algebra.ofId F (Completion F v)) t))

/-- LS Theorem 6.4.A for `Δ_I` and `Δ_2` (also written `Δ_III₂`). -/
def TorusProductStatement : Prop :=
  GlobalTorusTateNakayamaStatement → TorusLocalizationStatement →
  ∀ {F : Type} [Field F] [NumberField F],
    (∀ {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
      (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
      [LocallyOfFiniteType a.cover.X.hom] (i : Embeddings F)
      (κ : fixedDual (geometricAction F a.scTorus)) (d : Places F → ℂˣ),
      IsDeltaIFamily a i κ d → HasFiniteProduct d 1) ∧
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (P : WeilPairings.{u,w} T)
      (t : Lie.AffinePoints T.toGrp F) (d : Places F → ℂˣ),
      IsDeltaTwoFamily P t d → HasFiniteProduct d 1

end Langlands.Endoscopy.TransferFactor.Global
