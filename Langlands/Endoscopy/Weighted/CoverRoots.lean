import Langlands.Endoscopy.Weighted.SimplyConnectedLevi

/-!
# The roots and the split centre of the simply connected cover of a Levi subgroup

Two facts about the preimages `L_sc ⊇ R_sc` in the simply connected cover `D_sc` of the derived
group of `D` of the Levi subgroups `L_Q ⊇ R` of `D` (Waldspurger §4.4, pp. 144–147), stated in
the language of `CoverLevi` and `CoverArrangement`:

* `CoverRestrictedRootStatement`: the nonzero weights of the split central torus `A_{R_sc}` of
  `R_sc` on the Lie algebra of `L_sc` are the restrictions, through `τ : A_{R_sc} → A_R`, of the
  relative roots of `D` that vanish on the cocharacter cutting out the face of `L_Q`;
* `CoverSubtorusSpaceStatement`: every vector of `𝔞_R` orthogonal to `𝔞_D` lies in the image
  `τ_*(𝔞_{R_sc})` of the cocharacters of `A_{R_sc}`.

They are the group-theoretic inputs of the comparison of the weights `v^{L_Q}_R` and
`v^{L_sc}_{R_sc}` in Waldspurger's §4.4 (p. 147).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

/-- **The restricted roots of the cover** (Waldspurger §4.4, pp. 144–146). Let `L_Q` be the
centralizer in `D` of the cocharacter `ν_Q` of `A_R` cutting out the face `Q`, and `L_sc ⊇ R_sc`
the preimages of `L_Q ⊇ R` in the simply connected cover of the derived group of `D`, with a
Euclidean realization: a split torus `A₀s` of `L_sc` and the split central torus `A_{R_sc}` of
`R_sc` with `τ : A_{R_sc} → A_R`. A nonzero character `ψ` of `A_{R_sc}` is the restriction
`ψ = χ ∘ τ` of a relative root `χ` of the split torus `A₀` of `D` with `⟨χ, ν_Q⟩ = 0` (a root
of `L_Q`) exactly when it is the restriction of a relative root of `A₀s` in `L_sc`.

Both sides say that `ψ` is a nonzero weight of `A_{R_sc}`: on the Lie algebra of `L_Q`, through
`L_sc → L_Q`, and on that of `L_sc`. The map `L_sc → L_Q` is a central isogeny onto the derived
group of `L_Q`, so it identifies the weight spaces of nonzero weights, and the centre of `L_Q`
only carries the weight `0`. -/
def CoverRestrictedRootStatement : Prop :=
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
    (CA : CoverArrangement.{u, v, w, w'} CL) (ψ : characterLattice CA.Vs.torus), ψ ≠ 0 →
    ((∃ χ ∈ relativeRoots i₀, latticePairing A₀ χ (FLv.ν ≫ V.f) = 0 ∧ CA.τ ≫ V.f ≫ χ = ψ) ↔
      ∃ χs ∈ relativeRoots CA.i₀s, CA.Vs.f ≫ χs = ψ)

/-- **The image of the split centre of the cover** (Waldspurger §4.4, p. 147). For an actual
arrangement `A`, a face `Q` with its Levi subgroup `L_Q`, and the preimages `L_sc ⊇ R_sc` with a
Euclidean realization, every vector of `𝔞_R` orthogonal to `𝔞_D` (the central space of the roots
of `D`) is in the span `τ_*(𝔞_{R_sc})` of the vectors of the cocharacters of `A_{R_sc}`.

The torus `τ(A_{R_sc})` is, up to isogeny, the identity component of `A_R ∩ D_der`, whose real
cocharacters are the vectors of `𝔞_R` in the span of the coroots of `D`; by the invariance of
the inner product under the relative Weyl group of `D` (`CentralizerArrangement.reflections`),
the coroots are proportional to the roots, so that span is the orthogonal complement of `𝔞_D`.
-/
def CoverSubtorusSpaceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C) (A : CentralizerArrangement.{u, v, w, w'} L)
    {Q : Finset A.E} (FLv : FaceLevi A.Rr A.V Q) (CL : CoverLevi FLv)
    (CA : CoverArrangement.{u, v, w, w'} CL),
    A.Rr.subtorusSpace A.V.f ⊓ (centralSpace A.R)ᗮ ≤ A.Rr.subtorusSpace (CA.τ ≫ A.V.f)

end Langlands.Endoscopy.Weighted
