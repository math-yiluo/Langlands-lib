import Langlands.Endoscopy.Weighted.CentralizerModel
import Langlands.Endoscopy.Weighted.CentralizerDescent
import Langlands.GroupScheme.Rational.RelativeRoots
import Langlands.GroupScheme.Dynamic.Basic

/-! # Actual root arrangements and Iwasawa heights for the centralizer descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F]
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A realization of a finite set `R ⊆ E` as the relative roots of a split torus `i : A₀ → G`:
the real cocharacter space `ℝ ⊗ X_*(A₀)` is identified with a subspace of `E`, and `R` is the
set of vectors of that subspace representing a relative root through the pairing of characters
with cocharacters, together with an auxiliary root set `pad` spanning the orthogonal complement
of the subspace. The roots of `pad` vanish on the subspace, so they cut no chamber, face or Levi
space of a subspace of it; they make the flats and the central space of `R` those computed inside
the subspace, which lets the realizations of two groups of different ranks share one `E`. -/
structure RootRealization {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} (i : A₀.toGrp ⟶ G) (R : Finset E) where
  split : IsSplitTorus A₀.toGrp
  space : Submodule ℝ E
  equiv : (ℝ ⊗[ℤ] cocharacterLattice A₀) ≃ₗ[ℝ] space
  pad : Finset E
  padRoots : IsRootSet pad
  padSpan : Submodule.span ℝ (pad : Set E) = spaceᗮ
  roots : ∀ α : E, α ∈ R ↔ α ∈ pad ∨ α ∈ space ∧ ∃ χ ∈ relativeRoots i,
    ∀ ν : cocharacterLattice A₀, ⟪α, (equiv (1 ⊗ₜ ν) : E)⟫ = (latticePairing A₀ χ ν : ℝ)

/-- The restriction `χ ∘ f` of a rational character `χ` of `M` along `f : A → M`, as a character
of the commutative group scheme `A`. -/
def restrictCharacter {A : CommGroupScheme (Spec (CommRingCat.of F))}
    {M : GroupScheme (Spec (CommRingCat.of F))} (f : A.toGrp ⟶ M) (χ : rationalCharacters M) :
    characterLattice A :=
  Additive.ofMul (f ≫ Additive.toMul χ)

namespace RootRealization

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  (Rr : RootRealization i R) {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The vector of `E` representing a cocharacter of `A₀`. -/
def vector (ν : cocharacterLattice A₀) : E := Rr.equiv (1 ⊗ₜ ν)

/-- The real span in `E` of the cocharacters of a torus `f : A → A₀`. For the maximal split
central torus of a Levi subgroup this is the space `𝔞`. -/
def subtorusSpace (f : A ⟶ A₀) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun ν : cocharacterLattice A => Rr.vector (ν ≫ f))

theorem vector_mem_subtorusSpace (f : A ⟶ A₀) (ν : cocharacterLattice A) :
    Rr.vector (ν ≫ f) ∈ Rr.subtorusSpace f :=
  Submodule.subset_span ⟨ν, rfl⟩

/-- The inner product of `E` is invariant under the relative Weyl group on the realized roots:
for every root `α` of `R` in the realized subspace, some rational point `n` of the normalizer of
`A₀` acts on the cocharacters of `A₀` as the orthogonal reflection in `α`,
`ν ↦ ν - (2 ⟪ν, α⟫ / ⟪α, α⟫) α`. -/
def RealizesReflections : Prop :=
  ∀ α ∈ R, α ∈ Rr.space → ∃ n : normalizerPoints i, ∀ ν : cocharacterLattice A₀,
    Rr.vector (ν ≫ (normalizingAut i n).hom) =
      Rr.vector ν - (2 * ⟪Rr.vector ν, α⟫ / ⟪α, α⟫) • α

variable [FiniteDimensional ℝ E]

/-- The subgroups `N` of the chambers of the subtorus space are the rational points of the
unipotent radicals: at the chamber of a regular cocharacter `ν` of `A`, `N` is the rational
points of the dynamic unipotent subgroup `U_G(ν)`. -/
def RealizesUnipotent (f : A ⟶ A₀) (N : Finset E → Subgroup (rationalPoints G)) : Prop :=
  ∀ ν : cocharacterLattice A, IsRegular R (Rr.subtorusSpace f) (Rr.vector (ν ≫ f)) →
    N (posSet R (Rr.vector (ν ≫ f))) =
      (Dynamic.unipotent (CommGroupScheme.groupHom (ν ≫ f) ≫ i)).rationalPoints

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The pairing of characters with the subtorus space is the pairing of their restrictions to
`A` with cocharacters: `⟨χ, ν⟩ = ⟨χ ∘ fM, ν⟩`. -/
def RealizesPairing (f : A ⟶ A₀) {M : GroupScheme (Spec (CommRingCat.of F))}
    (fM : A.toGrp ⟶ M) {θ : rationalPoints M ≃* rationalPoints M}
    (pair : fixedCharacters M θ → StrongDual ℝ (Rr.subtorusSpace f)) : Prop :=
  ∀ (χ : fixedCharacters M θ) (ν : cocharacterLattice A),
    pair χ ⟨Rr.vector (ν ≫ f), Rr.vector_mem_subtorusSpace f ν⟩ =
      (latticePairing A (restrictCharacter fM χ.val) ν : ℝ)

end RootRealization

variable [FiniteDimensional ℝ E] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The maximal split torus `A_M̃` of the identity component of the `δ`-fixed centre of a Levi
subgroup `m : M → G`, through the torus `A₀` of a root realization. It is split, maps to `A₀`
and to `M` compatibly, is fixed by `δ`, has centralizer `M`, and restriction of characters
identifies the `θ`-fixed characters of `M` with a subgroup of finite index of `X^*(A)`. -/
structure LeviTorus {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
    (_Rr : RootRealization i R) {M : GroupScheme (Spec (CommRingCat.of F))} (m : M ⟶ G)
    (δ : G ⟶ G) (θ : rationalPoints M ≃* rationalPoints M) where
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  split : IsSplitTorus torus.toGrp
  f : torus ⟶ A₀
  fM : torus.toGrp ⟶ M
  inLevi : fM ≫ m = CommGroupScheme.groupHom f ≫ i
  fixed : CommGroupScheme.groupHom f ≫ i ≫ δ = CommGroupScheme.groupHom f ≫ i
  centralizer : (torusCentralizer (CommGroupScheme.groupHom f ≫ i)).IsRepresentedBy m
  injective : ∀ χ χ' : fixedCharacters M θ,
    restrictCharacter fM χ.val = restrictCharacter fM χ'.val → χ = χ'
  finiteIndex : ∀ ψ : characterLattice torus, ∃ n : ℕ, 0 < n ∧
    ∃ χ : fixedCharacters M θ, restrictCharacter fM χ.val = n • ψ

namespace CentralizerPoint

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {X : Type v}
  {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)

/-- The topology of `D(F)` induced by `F`, as for every affine group scheme in
`TwistedHeightData`. -/
instance : TopologicalSpace (rationalPoints P.D) := twistedHeightTopology P.D

end CentralizerPoint

section Actual

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {A₀' : CommGroupScheme (Spec (CommRingCat.of F))}
  {i' : A₀'.toGrp ⟶ G} {R' : Finset E} {A₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}

/-- Height data for the centralizer descent are **actual** when they are built on the given
models, Levi subgroups and maps, with pairings and unipotent subgroups realized by the given
tori. On `G`: the model `K`, the Levi `M` with `θ = Ad(δ)`, and the torus `A_M̃`. On `D`: the
model `K_η`, the Levi `R` of `D` with the identity automorphism, and the torus `A_R`. The map
`j` is the inclusion `D(F) → G(F)` and the Levi map is the inclusion `R(F) → M(F)`. -/
def CentralizerHeightData.IsActual (L : CentralizerLevi C)
    {UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D)))}
    (Rr' : RootRealization i' R') (V' : LeviTorus Rr' m T.δ.hom T.leviAction)
    (Rr : RootRealization i₀ R) (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _))
    (CH : CentralizerHeightData B U M R' (Rr'.subtorusSpace V'.f)
      (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
      (Rr.subtorusSpace V.f)) : Prop :=
  CH.twisted.ambient = T.ambient ∧ CH.twisted.levi = T.levi ∧
    CH.twisted.embedM = rationalPoints.map m ∧ CH.twisted.θ = T.leviAction ∧
    Rr'.RealizesPairing V'.f V'.fM CH.twisted.pair ∧
    Rr'.RealizesUnipotent V'.f CH.twisted.N ∧
    CH.centralizer.ambient = C.model ∧
    CH.centralizer.embedM = rationalPoints.map (L.l ≫ L.p) ∧
    CH.centralizer.θ = MulEquiv.refl _ ∧
    Rr.RealizesPairing V.f V.fM CH.centralizer.pair ∧
    Rr.RealizesUnipotent V.f CH.centralizer.N ∧
    CH.j = rationalPoints.map P.incl ∧ CH.leviMap = rationalPoints.map L.rM

end Actual

/-- **Actual Iwasawa heights for the centralizer descent** (Waldspurger §4.3, pp. 142–144).
Take the twisted hyperspecial Levi data, a prime-to-`p` point `η` with connected centralizer
`D`, a model in good position, and a Levi subgroup `R` of `D` with `T* ⊆ R ⊆ M_η`. Take root
realizations in one Euclidean space `E`: on the twisted side, roots `R'` of a torus of `G` with
the torus `A_M̃` spanning `b = 𝔞_M̃`; on the side of `D`, roots `R` of a torus of `D` with the
torus `A_R` spanning `a = 𝔞_R`. Suppose that `A_M̃ → A_R` is compatible with both
realizations and that the kernel in `𝔞_R` of the characters of `M` restricted to `R` is
orthogonal to `𝔞_M̃`. Then there are height data on `G` and on `D`, as in
`CentralizerHeightData`, built on these models, Levi subgroups and maps, whose pairings and
unipotent subgroups are the actual ones. -/
def CentralizerHeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (_hK : UD.K = C.model.integralPoints) (_ho : UD.origin = 1)
    {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A₀' : CommGroupScheme (Spec (CommRingCat.of F))} {i' : A₀'.toGrp ⟶ G} {R' : Finset E}
    (Rr' : RootRealization i' R') (V' : LeviTorus Rr' m T.δ.hom T.leviAction)
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
    (Rr : RootRealization i₀ R) (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _))
    (g : V'.torus ⟶ V.torus)
    (_hg : CommGroupScheme.groupHom g ≫ V.fM ≫ L.rM = V'.fM)
    (_hκ : ∀ ν : cocharacterLattice V'.torus,
      Rr'.vector (ν ≫ V'.f) = Rr.vector (ν ≫ g ≫ V.f))
    (_horth : ∀ ν : cocharacterLattice V.torus,
      (∀ χ : fixedCharacters M T.leviAction,
        latticePairing V.torus (restrictCharacter (V.fM ≫ L.rM) χ.val) ν = 0) →
      ∀ ν' : cocharacterLattice V'.torus, ⟪Rr.vector (ν ≫ V.f), Rr'.vector (ν' ≫ V'.f)⟫ = 0),
    ∃ CH : CentralizerHeightData B U M R' (Rr'.subtorusSpace V'.f)
        (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
        (Rr.subtorusSpace V.f), CH.IsActual L Rr' V' Rr V

section Actual

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {A₀' : CommGroupScheme (Spec (CommRingCat.of F))}
  {i' : A₀'.toGrp ⟶ G} {R' : Finset E} {A₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}

/-- **Waldspurger's lemma of §4.3 for the actual heights** (p. 143). Given the actual heights of
`CentralizerHeightStatement`, root systems `R'` and `R`, Levi spaces `𝔞_M̃` and `𝔞_R`, an
inclusion of central spaces and a transverse offset `ξ`, the twisted weight at every point `x`
of `D(F)` whose two heights are positive orthogonal sets is the descent weight at the height
of `x` in `D`. The inclusion `𝔞_M̃ ⊆ 𝔞_R` follows from the compatibility of the two tori. -/
theorem twistedWeight_eq_descentWeight_of_centralizerHeight
    (hHt : CentralizerHeightStatement.{u, v, w, w'}) (hW : WeightHullStatement.{w'})
    (hP : WeightProjectionStatement.{w'}) (L : CentralizerLevi C)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (hK : UD.K = C.model.integralPoints) (ho : UD.origin = 1)
    (Rr' : RootRealization i' R') (V' : LeviTorus Rr' m T.δ.hom T.leviAction)
    (Rr : RootRealization i₀ R) (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _))
    (g : V'.torus ⟶ V.torus)
    (hg : CommGroupScheme.groupHom g ≫ V.fM ≫ L.rM = V'.fM)
    (hκ : ∀ ν : cocharacterLattice V'.torus,
      Rr'.vector (ν ≫ V'.f) = Rr.vector (ν ≫ g ≫ V.f))
    (horth : ∀ ν : cocharacterLattice V.torus,
      (∀ χ : fixedCharacters M T.leviAction,
        latticePairing V.torus (restrictCharacter (V.fM ≫ L.rM) χ.val) ν = 0) →
      ∀ ν' : cocharacterLattice V'.torus, ⟪Rr.vector (ν ≫ V.f), Rr'.vector (ν' ≫ V'.f)⟫ = 0)
    (hR' : IsRootSet R') (hb : IsLeviSpace R' (Rr'.subtorusSpace V'.f)) (hR : IsRootSet R)
    (ha : IsLeviSpace R (Rr.subtorusSpace V.f)) (hzR : centralSpace R' ≤ centralSpace R)
    {ξ : E} (hξ : IsTransverseOffset R (Rr'.subtorusSpace V'.f) (Rr.subtorusSpace V.f) ξ) :
    ∃ CH : CentralizerHeightData B U M R' (Rr'.subtorusSpace V'.f)
        (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
        (Rr.subtorusSpace V.f), CH.IsActual L Rr' V' Rr V ∧
      ∀ x : rationalPoints P.D,
        IsPositiveOrthogonalSet R' (Rr'.subtorusSpace V'.f) (-CH.twisted.height (CH.j x)) →
        IsPositiveOrthogonalSet R (Rr.subtorusSpace V.f) (-CH.centralizer.height x) →
        twistedWeight R' (Rr'.subtorusSpace V'.f) (CH.twisted.height (CH.j x)) =
          descentWeight R (Rr'.subtorusSpace V'.f) (centralSpace R') (Rr.subtorusSpace V.f) ξ
            (CH.centralizer.height x) := by
  obtain ⟨CH, hCH⟩ := hHt T P C L UD hK ho Rr' V' Rr V g hg hκ horth
  have hba : Rr'.subtorusSpace V'.f ≤ Rr.subtorusSpace V.f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ν, rfl⟩
    show Rr'.vector (ν ≫ V'.f) ∈ Rr.subtorusSpace V.f
    rw [hκ ν, ← Category.assoc]
    exact Rr.vector_mem_subtorusSpace V.f (ν ≫ g)
  exact ⟨CH, hCH, fun x hH' hH =>
    CH.twistedWeight_eq_descentWeight hW hP hR' hb hR ha hba hzR hξ x hH' hH⟩

end Actual

end Langlands.Endoscopy.Weighted
