import Langlands.Endoscopy.Weighted.SimplyConnectedLevi

/-!
# Cocharacters of the split centre of a Levi subgroup lying in the derived group

For the preimages `L_sc ⊇ R_sc` in the simply connected cover `D_sc` of the derived group
`D_der` of `D` of the Levi subgroups `L_Q ⊇ R` of `D` (Waldspurger §4.4, pp. 144–147), with the
split central torus `A_{R_sc}` of `R_sc` and its map `τ : A_{R_sc} → A_R`
(`CoverArrangement`), every cocharacter of `A_R` whose image lies in `D_der` has a positive
multiple of the form `τ ∘ ν` for a cocharacter `ν` of `A_{R_sc}`. In other words the image of
`τ` contains, up to isogeny, the identity component of `A_R ∩ D_der`.

The module states this as `CoverDerivedCocharacterStatement` and does not prove it.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

/-- **Cocharacters of `A_R` in the derived group come from the split centre of the cover**
(Waldspurger §4.4, p. 147). Let `D_der → D` be the derived group of `D`, `D_sc → D_der` its
simply connected cover, `L_sc ⊇ R_sc` the preimages in `D_sc` of the Levi subgroups `L_Q ⊇ R`
of `D`, and `A_{R_sc}` the split central torus of `R_sc` with `τ : A_{R_sc} → A_R` compatible
with `R_sc → R` (`CoverLevi`, `CoverArrangement`). If a cocharacter `ν` of `A_R`, composed with
`A_R → A₀ → D`, factors through `D_der → D`, then some positive multiple `n ν` is `τ ∘ νs` for a
cocharacter `νs` of `A_{R_sc}`.

Mathematically: a positive multiple of the cocharacter of `D_der` lifts through the central
isogeny `D_sc → D_der`; the lift lies in the preimage `R_sc` of `R`, and it is central there
because `A_R` is central in `R` and `R_sc` is connected; a split central cocharacter of `R_sc`
has a positive multiple in the split central torus `A_{R_sc}`; and `τ` is compatible with
`R_sc → R`, whose restriction to `A_R` is injective on cocharacters. -/
def CoverDerivedCocharacterStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C)
    {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
    (Rr : RootRealization i₀ R) (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _))
    {Q : Finset E} (FLv : FaceLevi Rr V Q) (CL : CoverLevi FLv)
    (CA : CoverArrangement.{u, v, w, w'} CL) (ν : cocharacterLattice V.torus)
    (κ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ CL.derived),
    κ ≫ CL.d = CommGroupScheme.groupHom (ν ≫ V.f) ≫ i₀ →
      ∃ n : ℕ, 0 < n ∧ ∃ νs : cocharacterLattice CA.Vs.torus, νs ≫ CA.τ = n • ν

end Langlands.Endoscopy.Weighted
