import Langlands.Endoscopy.Weighted.SimplyConnectedLevi
import Langlands.GroupScheme.Rational.RelativeCentralDirections

/-!
# The torus of `R_sc` in `L_sc` and its map to `A_R`

Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009), §4.4, p. 144: `L_sc ⊇ R_sc`
are the preimages of the Levi subgroups `L_Q ⊇ R` of the connected centralizer `D` in the simply
connected cover of the derived group of `D`. The maximal split central torus `A_{R_sc}` of
`R_sc` has centralizer `R_sc` in `L_sc`, its rational characters come from those of `R_sc` up to
finite index, and the cover maps it to the torus `A_R` of `R` with finite kernel. These are the
facts on `A_{R_sc}` used by a Euclidean realization `CoverArrangement` of the cover; the
statement below asks for them with `A_{R_sc}` replaced by a split torus isogenous to it, which
also lifts to the given torus `V.torus` of `R`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.RealTorusSpace Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

/-- **The torus `A_{R_sc}` of `R_sc` in `L_sc`** (Waldspurger 2009, §4.4, p. 144). For a face
`Q` with its Levi subgroup `L_Q`, the torus `V.torus` of the Levi `R` of `D` and the preimages
`CL : CoverLevi FLv` of `L_Q ⊇ R` in the simply connected cover of the derived group of `D`
(`CL.levi` is `L_sc`, `CL.small` is `R_sc`), there are a commutative group scheme `S`, a
homomorphism `fM : S → R_sc` and a homomorphism `τ : S → V.torus` such that

* `S` is a split torus;
* the relative roots of `S` in `L_sc` (through `fM` and `R_sc ⊆ L_sc`) form a finite set;
* the centralizer of `S` in `L_sc` is `R_sc`;
* restriction along `fM` is injective on the rational characters of `R_sc`, and every character
  of `S` has a positive multiple that is such a restriction;
* the composite `S → R_sc → R` of `fM` with the cover map is `S → V.torus → R`;
* `τ` is injective on real cocharacters.

`A_{R_sc}` itself, or a split torus isogenous to it, plays `S`. -/
def CoverLeviTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C)
    {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
    (Rr : RootRealization i₀ R) (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _))
    {Q : Finset E} (FLv : FaceLevi Rr V Q) (CL : CoverLevi FLv),
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (fM : S.toGrp ⟶ CL.small)
      (τ : S ⟶ V.torus),
      IsSplitTorus S.toGrp ∧
      (relativeRoots (fM ≫ CL.rIncl)).Finite ∧
      (torusCentralizer (fM ≫ CL.rIncl)).IsRepresentedBy CL.rIncl ∧
      (∀ χ χ' : fixedCharacters CL.small (MulEquiv.refl _),
        restrictCharacter fM χ.val = restrictCharacter fM χ'.val → χ = χ') ∧
      (∀ ψ : characterLattice S, ∃ n : ℕ, 0 < n ∧
        ∃ χ : fixedCharacters CL.small (MulEquiv.refl _), restrictCharacter fM χ.val = n • ψ) ∧
      fM ≫ CL.πR = CommGroupScheme.groupHom τ ≫ V.fM ∧
      Function.Injective (cocharacterMapReal τ)

end Langlands.Endoscopy.Weighted
