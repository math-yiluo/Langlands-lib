import Langlands.Endoscopy.Weighted.CentralizerArrangement
import Langlands.GroupScheme.Rational.RootReflectionAssembly
import Langlands.GroupScheme.Rational.RelativeCentralDirections

/-!
# Inputs for the root arrangements of the centralizer descent

Five propositions about the groups that the Euclidean construction behind
`CentralizerArrangementStatement` uses: an invariant quadratic
form on the rational cocharacters of `G`, the relative root datum of `G̃` with the torus
`A_M̃`, the relative root datum of the connected centralizer `D` with the torus `A_R`, the
transfer of central directions from `G` to `D`, and the orthogonality of the kernel of the
`θ`-fixed characters of `M` in `𝔞_R` to `𝔞_M̃`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.RealTorusSpace Langlands.AlgebraicGeometry.PointTopology

universe u v w

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The data of a `LeviTorus` without a realization in a Euclidean space: a split torus `A`
mapping to the torus `A₀` of `i : A₀ → G` and to the Levi `m : M → G` compatibly, fixed by `δ`,
with centralizer `M`, such that restriction identifies the `θ`-fixed characters of `M` with a
subgroup of finite index of `X^*(A)`. -/
structure LeviTorusData {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} (i : A₀.toGrp ⟶ G)
    {M : GroupScheme (Spec (CommRingCat.of F))} (m : M ⟶ G) (δ : G ⟶ G)
    (θ : rationalPoints M ≃* rationalPoints M) where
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

namespace LeviTorusData

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
  {M : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G} {δ : G ⟶ G}
  {θ : rationalPoints M ≃* rationalPoints M}

/-- The real cocharacter space of the torus, inside that of `A₀`: the space `𝔞`. -/
def space (L : LeviTorusData i m δ θ) : Submodule ℝ (V A₀) :=
  LinearMap.range (cocharacterMapReal L.f)

/-- The `LeviTorus` with these data, for any realization of the relative roots of `i`. -/
def toLeviTorus (L : LeviTorusData i m δ θ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {R : Finset E}
    (Rr : RootRealization i R) : LeviTorus Rr m δ θ where
  torus := L.torus
  split := L.split
  f := L.f
  fM := L.fM
  inLevi := L.inLevi
  fixed := L.fixed
  centralizer := L.centralizer
  injective := L.injective
  finiteIndex := L.finiteIndex

end LeviTorusData

/-- The flat of `h₀` in the real cocharacter space of `A₀`: the common kernel of the relative
roots of `i` that vanish at `h₀`. -/
def rootFlat {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} (i : A₀.toGrp ⟶ G) (h₀ : V A₀) :
    Submodule ℝ (V A₀) :=
  rootAnnihilator A₀ {χ | χ ∈ relativeRoots i ∧ eval A₀ χ h₀ = 0}

/-- **An invariant quadratic form on the rational cocharacters of `G`.** For the twisted
hyperspecial Levi data `T`, there is a real function `Q` on the cocharacters `𝔾_m → G` that is
invariant under conjugation by `G(F)` and under `δ`, and that is a positive definite quadratic
form on the cocharacters of every split torus `S` embedded in `G`: some symmetric positive
definite bilinear form on `ℝ ⊗ X_*(S)` has the values of `Q` on the diagonal. -/
def TwistedCocharacterFormStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m),
    ∃ Q : ((Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) → ℝ,
      (∀ (g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
        (c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G), Q (c ≫ (G.innerIso g).hom) = Q c) ∧
      (∀ c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G, Q (c ≫ T.δ.hom) = Q c) ∧
      ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (s : S.toGrp ⟶ G),
        IsSplitTorus S.toGrp → Mono s.hom.hom.left →
        ∃ β : LinearMap.BilinForm ℝ (V S), β.IsSymm ∧ (∀ x, x ≠ 0 → 0 < β x x) ∧
          ∀ ν : cocharacterLattice S,
            β ((1 : ℝ) ⊗ₜ[ℤ] ν) ((1 : ℝ) ⊗ₜ[ℤ] ν) = Q (CommGroupScheme.groupHom ν ≫ s)

/-- **The relative root datum of `G̃`** (Waldspurger §2.1, p. 120, and p. 137). For the twisted
hyperspecial Levi data `T` there are a split torus `i : A₀ → G` (the torus `A_M̃₀` of a minimal
twisted Levi subgroup of `M̃`) with finitely many relative roots, reflection data for each
relative root, and the torus `A_M̃` (`LeviTorusData` for `m`, `δ`, `θ`) through `A₀`, whose real
cocharacter space `𝔞_M̃` is the flat of some point. -/
def TwistedRootDatumStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m),
    ∃ (A₀ : CommGroupScheme (Spec (CommRingCat.of F))) (i : A₀.toGrp ⟶ G)
      (_ : IsSplitTorus A₀.toGrp) (hi : Mono i.hom.hom.left),
      (relativeRoots i).Finite ∧ Nonempty (haveI := hi; RelativeRootReflectionData i) ∧
      ∃ (L : LeviTorusData i m T.δ.hom T.leviAction) (h₀ : V A₀), L.space = rootFlat i h₀

/-- **The relative root datum of the connected centralizer** (Waldspurger §4.3, p. 142). For a
prime-to-`p` point with connected centralizer `D`, a model `C` in good position, a Levi
subgroup `R` of `D` (`L`) and a torus `A_M̃` of `M̃` (`L'`), there are a split torus
`i₀ : A₀ → D` embedded in `G`, with finitely many relative roots and reflection data for each
of them, the torus `A_R` (`LeviTorusData` for `R` with the identity automorphism) through `A₀`,
whose real cocharacter space `𝔞_R` is the flat of some point, and a homomorphism
`A_M̃ → A_R` compatible with the maps to `M`. -/
def CentralizerRootDatumStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C)
    {A₀' : CommGroupScheme (Spec (CommRingCat.of F))} {i' : A₀'.toGrp ⟶ G}
    (L' : LeviTorusData i' m T.δ.hom T.leviAction),
    ∃ (A₀ : CommGroupScheme (Spec (CommRingCat.of F))) (i₀ : A₀.toGrp ⟶ P.D)
      (_ : IsSplitTorus A₀.toGrp) (hi : Mono i₀.hom.hom.left),
      Mono (i₀ ≫ P.incl).hom.hom.left ∧ (relativeRoots i₀).Finite ∧
      Nonempty (haveI := hi; RelativeRootReflectionData i₀) ∧
      ∃ (L₀ : LeviTorusData i₀ (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _))
        (g : L'.torus ⟶ L₀.torus) (h₀ : V A₀),
        CommGroupScheme.groupHom g ≫ L₀.fM ≫ L.rM = L'.fM ∧ L₀.space = rootFlat i₀ h₀

/-- **Central directions of `G` are central in `D`.** Let `S` be a split torus mapping to split
tori `A'` of `G` and `A` of the connected centralizer `D`, compatibly with `D → G`. A real
cocharacter of `S` whose image in `A'` is killed by every relative root of `A'` in `G` has its
image in `A` killed by every relative root of `A` in `D`. -/
def CentralizerCentralDirectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    {S A' A : CommGroupScheme (Spec (CommRingCat.of F))} (i' : A'.toGrp ⟶ G)
    (i₀ : A.toGrp ⟶ P.D) (f' : S ⟶ A') (f : S ⟶ A),
    IsSplitTorus S.toGrp → IsSplitTorus A'.toGrp → IsSplitTorus A.toGrp →
    CommGroupScheme.groupHom f' ≫ i' = CommGroupScheme.groupHom f ≫ i₀ ≫ P.incl →
    ∀ x : V S, cocharacterMapReal f' x ∈ relativeCentralDirections i' →
      cocharacterMapReal f x ∈ relativeCentralDirections i₀

/-- **Orthogonality of the extended form** (Waldspurger §4.3, p. 143). Let `Q` be a quadratic
form on the rational cocharacters of `G` as in `TwistedCocharacterFormStatement`. Let `A_M̃` be a
torus of `M̃` (`L'`), `A_R` a torus of the Levi `R` of `D` (`L₀`), and `g : A_M̃ → A_R`
compatible with the maps to `M`. If every `θ`-fixed character of `M` vanishes on the
cocharacter `ν` of `A_R`, then `ν` is orthogonal for `Q` to every cocharacter of `A_M̃`:
`Q(ν + g ν') = Q(ν) + Q(g ν')` in `G`. -/
def CentralizerOrthogonalityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C)
    (Q : ((Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) → ℝ),
    (∀ (g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
      (c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G), Q (c ≫ (G.innerIso g).hom) = Q c) →
    (∀ c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G, Q (c ≫ T.δ.hom) = Q c) →
    (∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (s : S.toGrp ⟶ G),
      IsSplitTorus S.toGrp → Mono s.hom.hom.left →
      ∃ β : LinearMap.BilinForm ℝ (V S), β.IsSymm ∧ (∀ x, x ≠ 0 → 0 < β x x) ∧
        ∀ ν : cocharacterLattice S,
          β ((1 : ℝ) ⊗ₜ[ℤ] ν) ((1 : ℝ) ⊗ₜ[ℤ] ν) = Q (CommGroupScheme.groupHom ν ≫ s)) →
    ∀ {A₀' A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i' : A₀'.toGrp ⟶ G}
      {i₀ : A₀.toGrp ⟶ P.D} (L' : LeviTorusData i' m T.δ.hom T.leviAction)
      (L₀ : LeviTorusData i₀ (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)) (g : L'.torus ⟶ L₀.torus),
      CommGroupScheme.groupHom g ≫ L₀.fM ≫ L.rM = L'.fM →
      ∀ ν : cocharacterLattice L₀.torus,
        (∀ χ : fixedCharacters M T.leviAction,
          latticePairing L₀.torus (restrictCharacter (L₀.fM ≫ L.rM) χ.val) ν = 0) →
        ∀ ν' : cocharacterLattice L'.torus,
          Q (CommGroupScheme.groupHom (ν + ν' ≫ g) ≫ L₀.fM ≫ L.rM ≫ m) =
            Q (CommGroupScheme.groupHom ν ≫ L₀.fM ≫ L.rM ≫ m) +
              Q (CommGroupScheme.groupHom (ν' ≫ g) ≫ L₀.fM ≫ L.rM ≫ m)

end Langlands.Endoscopy.Weighted
