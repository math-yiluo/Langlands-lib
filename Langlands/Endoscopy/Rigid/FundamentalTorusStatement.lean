import Langlands.Endoscopy.Rigid.AbelianizedStatement
import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # Statements: fundamental maximal tori and surjectivity on first cohomology
(Kottwitz 1986, Lemma 10.2; Kaletha 2016, Corollary 3.7(2) and §4.2, Step 3) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Kottwitz 1986, Lemma 10.2, for `Ḡ = G/Z` and a fundamental maximal torus: let `F` be a
nonarchimedean local field of characteristic `0`, or `F ≅ ℝ`, or `F ≅ ℂ`, with separable closure
`K`, and let `[Z → G]` be an object of `𝓡` with quotient `q : G → Ḡ`. Then there are an object
`[Z_S → S]` of `𝒯` with quotient `S → S̄`, a maximal torus `f : S → G`, a map `f̄ : S̄ → Ḡ`
compatible with the quotients and an isomorphism `g : Z_S → Z` compatible with the embeddings
into `S` and `G`, such that `f̄` induces a surjection `H¹(Γ, S̄(K)) → H¹(Γ, Ḡ(K))` on the classes
with a locally constant representative (all of Galois cohomology for discrete coefficients).
A fundamental maximal torus `S` of `G` with `S̄ = S/Z` gives such data, since `S/Z` is a
fundamental maximal torus of `G/Z`. -/
def FundamentalTorusH1SurjectiveStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K],
    ((∃ (v : ValuativeRel F) (t : TopologicalSpace F),
        @IsNonarchimedeanLocalField F _ v t ∧ CharZero F) ∨
      Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) →
    ∀ X : ReductiveObject F, X.IsValid K →
      ∃ (T : TorusObject F) (_ : T.IsValid K) (f : T.S.toGrp ⟶ X.G)
        (fbar : T.Sbar.toGrp ⟶ X.Gbar) (g : T.Z ⟶ X.Z) (_ : T.z ≫ f = g ≫ X.z),
        CommGroupScheme.groupHom T.q ≫ fbar = f ≫ X.q ∧ IsMaximalTorus f ∧ IsIso g ∧
          Function.Surjective (LocalDuality.mapContinuousH1
            (affinePointsTarget T.Sbar.toGrp fbar (CommAlgCat.of F K))
            (affinePointsTarget_smul fbar))

/-- Kaletha 2016, Corollary 3.7(2), with the existence of a fundamental maximal torus: for the
canonical extension `W` of a local field `F` of characteristic `0` and an object `[Z → G]` of
`𝓡`, there are an object `[Z_S → S]` of `𝒯`, a maximal torus `f : S → G`, a map `f̄ : S̄ → Ḡ`
compatible with the quotients and an isomorphism `g : Z_S → Z` compatible with the embeddings,
such that `f` induces a surjection `H¹(u → W, Z_S → S) → H¹(u → W, Z → G)`. Kaletha proves this
for every fundamental maximal torus `S` of `G`. -/
def FundamentalTorusRigidSurjectiveStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ X : ReductiveObject F, X.IsValid K →
      ∃ (T : TorusObject F) (_ : T.IsValid K) (f : T.S.toGrp ⟶ X.G)
        (fbar : T.Sbar.toGrp ⟶ X.Gbar) (g : T.Z ⟶ X.Z) (hz : T.z ≫ f = g ≫ X.z),
        CommGroupScheme.groupHom T.q ≫ fbar = f ≫ X.q ∧ IsMaximalTorus f ∧ IsIso g ∧
          Function.Surjective (schemeMap W T.z X.z f g hz)

/-- Kaletha's proof of Corollary 3.7(2) from Kottwitz's Lemma 10.2: the surjectivity of
`H¹(Γ, S̄) → H¹(Γ, Ḡ)` gives the surjectivity of `H¹(u → W, Z_S → S) → H¹(u → W, Z → G)`, through
the surjection `H¹(u → W, Z → G) → H¹(Γ, Ḡ)` of Proposition 3.6 and the twisting argument for
the central subgroup `Z`. -/
def FundamentalTorusRigidReductionStatement : Prop :=
  FundamentalTorusH1SurjectiveStatement.{u} → FundamentalTorusRigidSurjectiveStatement.{u}

/-- Kaletha 2016, §4.2, Step 3, from Corollary 3.7(2): every element of `H¹_ab(u → W, Z → G)` is
the image of a class of `H¹(u → W, Z_S → S)` for an object `[Z_S → S]` of `𝒯` mapping to
`[Z → G]`, so a family `Ȳ_{+,tor}(Z → G) → H¹_ab(u → W, Z → G)` that extends the family of
Theorem 4.8 along morphisms from `𝒯` is unique. -/
def ReductiveIsomorphismUniquenessReductionStatement : Prop :=
  FundamentalTorusRigidSurjectiveStatement.{u} → ReductiveIsomorphismUniquenessStatement.{u}

end Langlands.Endoscopy.Rigid
