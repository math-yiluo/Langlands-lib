import Langlands.Endoscopy.Rigid.Isocrystal

/-! # Kottwitz's isomorphism `X_*(S)_Γ → B(S)` for tori
("vs isocrystals", §3.1, (3.2)–(3.4)) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- The norm `N_{E/F}(y) = ∑_{τ ∈ Γ_{E/F}} τ(y)` of a cocharacter, for the level `E` attached to
`N = Gal(K/E)`. -/
def cocharacterNorm {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (N : OpenNormalSubgroup (K ≃ₐ[F] K)) (y : Ylat F K S) : Ylat F K S :=
  ∑ τ : (Level.ofSubgroup N).Quot, LocalDuality.torusAction F K S (Quotient.out τ) y

/-- `N = Gal(K/E)` acts trivially on `X_*(S)`, i.e. `E` splits `S`. -/
def SplitsAt (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (N : OpenNormalSubgroup (K ≃ₐ[F] K)) : Prop :=
  ∀ σ : K ≃ₐ[F] K, σ ∈ (N : Subgroup (K ≃ₐ[F] K)) →
    ∀ m : Ylat F K S, LocalDuality.torusAction F K S σ m = m

variable (E : DExtension F K)

/-- A family of maps `X_*(S) → B(S)` indexed by the tori `S` over `F`. For a torus `S`, the centre
is `S` itself, so `B(S) = B(S)_bas` is `BasicH1 E (𝟙 S)`. -/
abbrev KottwitzTorusFamily :=
  ∀ S : CommGroupScheme (Spec (CommRingCat.of F)), IsTorus S.toGrp →
    Ylat F K S → BasicH1 E (𝟙 S.toGrp)

/-- The class in `B(S)` of a basic cocycle. -/
def BasicH1.mk {G : GroupScheme (Spec (CommRingCat.of F))}
    {C : CommGroupScheme (Spec (CommRingCat.of F))} (c : C.toGrp ⟶ G)
    (z : {z // IsBasicCocycle E c z}) : BasicH1 E c :=
  Quotient.mk _ z

/-- The properties of Kottwitz's map `X_*(S) → B(S)` ("vs isocrystals" (3.2)–(3.4)):

* it is natural for homomorphisms of tori `f : S → S'`: if a basic cocycle `z` represents the image
  of `y`, then `f ∘ z` represents the image of `f_*(y)`;
* composed with the Newton map `B(S) → Hom_F(𝔻, S) = [X_*(S) ⊗ ℚ]^Γ` it is
  `N^⋄(y) = [E : F]⁻¹ N_{E/F}(y)` for any `E` splitting `S`. As a homomorphism `𝔻 → S` this is
  `x ↦ N_{E/F}(y)(x_E)`, since the projection `𝔻 → 𝔾_m` to the level `E` is the character
  `1/[E : F]` of `X^*(𝔻) = ℚ`. So the restriction to `𝔻` of every representing cocycle is this
  homomorphism.

These two properties determine the family. On an induced torus the Newton map is injective,
because `H¹(Γ, S) = 0`. Every torus is a quotient `S̃ → S` of an induced torus with
`X_*(S̃) → X_*(S)` surjective, and naturality then fixes the value on `S`. -/
structure IsKottwitzTorusFamily (kappa : KottwitzTorusFamily E) : Prop where
  natural : ∀ (S S' : CommGroupScheme (Spec (CommRingCat.of F))) (hS : IsTorus S.toGrp)
    (hS' : IsTorus S'.toGrp) (f : S ⟶ S') (y : Ylat F K S)
    (z : {z // IsBasicCocycle E (𝟙 S.toGrp) z}) (z' : {z // IsBasicCocycle E (𝟙 S'.toGrp) z}),
    BasicH1.mk E _ z = kappa S hS y →
    (∀ e, z'.val.val e = affinePointsTarget S.toGrp (CommGroupScheme.groupHom f)
      (CommAlgCat.of F K) (z.val.val e)) →
    BasicH1.mk E _ z' = kappa S' hS' (latticeMap f y)
  newton : ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (hS : IsTorus S.toGrp)
    (y : Ylat F K S) (N : OpenNormalSubgroup (K ≃ₐ[F] K)), SplitsAt S N →
    ∀ z : {z // IsBasicCocycle E (𝟙 S.toGrp) z}, BasicH1.mk E _ z = kappa S hS y →
      ∀ x : DPoints F K, z.val.val (E.incl x) = cocharacterEvalHom (cocharacterNorm N y) (x.val N)

end Langlands.Endoscopy.Rigid
