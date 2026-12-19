import Langlands.Endoscopy.Weighted.CentralizerCover

/-! # Inputs for the actual heights on `L_sc`

Two facts that Waldspurger (*À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.4, pp. 146–147) uses about the preimage `L_sc` of a face Levi subgroup `L_Q` in the
simply connected cover `D_SC`, and the statement that they give actual heights on `L_sc`
(`LeviCoverHeightStatement`). See the Markdown page for the correspondence with the source.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

/-- **Good position of `K_SC` with respect to `L_sc`, and the Iwasawa decomposition of
`L_sc(F)`** (Waldspurger 2009, §4.4, p. 146).

For a face Levi subgroup `FLv` (the Levi subgroup `L_Q` of `D` of the face `Q`), its preimage
`FC.group = L_sc` in the simply connected cover `Cv.cover = D_SC` and the preimage
`Cv.leviSc = R_sc` of `R`:

* `L_sc` has a reductive integral model whose integral points are the preimage of
  `K_SC = Cv.model.integralPoints` under `FC.incl : L_sc ⟶ D_SC`;
* `R_sc` has a reductive integral model whose integral points are the preimage of `K_SC` under
  `Cv.iR : R_sc ⟶ D_SC`;
* for every cocharacter `ν'` of `A_R` (`A.V.torus`) that is regular for the roots
  `leviRoots A.R Q` of `L_Q` in `𝔞_R`, every `g ∈ L_sc(F)` factors as `g = u · r · k` with
  `π(u)` in the unipotent radical `U(ν')(F)` of the parabolic subgroup of `L_Q` defined by
  `ν'`, `r ∈ R_sc(F)` (embedded by `FC.rS`) and `k ∈ L_sc(F)` with image in `K_SC`. -/
def LeviCoverPositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C) (A : CentralizerArrangement.{u, v, w, w'} L)
    {Q : Finset A.E} (FLv : FaceLevi A.Rr A.V Q) (Cv : CentralizerCover L)
    (FC : FaceCover Cv FLv),
    (∃ ML : LocalFieldIntegralModel F FC.group, IsReductive ML.group ∧
      ML.integralPoints = Cv.model.integralPoints.comap (rationalPoints.map FC.incl)) ∧
    (∃ MR : LocalFieldIntegralModel F Cv.leviSc, IsReductive MR.group ∧
      MR.integralPoints = Cv.model.integralPoints.comap (rationalPoints.map Cv.iR)) ∧
    ∀ ν' : cocharacterLattice A.V.torus,
      IsRegular (leviRoots A.R Q) (A.Rr.subtorusSpace A.V.f) (A.Rr.vector (ν' ≫ A.V.f)) →
      ∀ g : rationalPoints FC.group, ∃ (u : rationalPoints FC.group)
        (r : rationalPoints Cv.leviSc) (k : rationalPoints FC.group),
        rationalPoints.map FC.π u ∈
          (Dynamic.unipotent
            (CommGroupScheme.groupHom ν' ≫ A.V.fM ≫ FLv.rL)).rationalPoints ∧
        rationalPoints.map FC.incl k ∈ Cv.model.integralPoints ∧
        g = u * rationalPoints.map FC.rS r * k

/-- **The rational characters of `R_sc` and of `R`** (Waldspurger 2009, §1.3 and §4.4,
p. 147).

For the preimage `Cv.leviSc = R_sc` of `R = L.R` in the simply connected cover of the derived
group of `D = P.D`, with `Cv.πR : R_sc ⟶ R`:

* every rational character of `R_sc` has a positive multiple that is the restriction of a
  rational character of `R`;
* every rational character of `R` whose restriction to `R_sc` is trivial has a positive
  multiple that is the restriction of a rational character of `D` along the inclusion
  `L.l ≫ L.p : R ⟶ D`. -/
def LeviCoverCharacterStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C) (Cv : CentralizerCover L),
    (∀ χ : rationalCharacters Cv.leviSc, ∃ n : ℕ, 0 < n ∧
      ∃ χ' : rationalCharacters L.R, characterRestrict Cv.πR χ' = n • χ) ∧
    ∀ χ : rationalCharacters L.R, characterRestrict Cv.πR χ = 0 →
      ∃ n : ℕ, 0 < n ∧ ∃ ψ : rationalCharacters P.D, characterRestrict (L.l ≫ L.p) ψ = n • χ

/-- The two inputs `LeviCoverPositionStatement` and `LeviCoverCharacterStatement`. -/
def LeviCoverHeightInputStatement : Prop :=
  LeviCoverPositionStatement.{u, v, w, w'} ∧ LeviCoverCharacterStatement.{u, v, w}

/-- **Reduction of `LeviCoverHeightStatement` to its two inputs**: the good position of
`K_SC` with the Iwasawa decomposition of `L_sc(F)`, and the comparison of the rational
characters of `R_sc` and `R`, give actual heights on `L_sc`. -/
def LeviCoverHeightReductionStatement : Prop :=
  LeviCoverHeightInputStatement.{u, v, w, w'} → LeviCoverHeightStatement.{u, v, w, w'}

end Langlands.Endoscopy.Weighted
