import Langlands.Endoscopy.Rigid.IsocrystalTorus
import Langlands.Endoscopy.Rigid.TateNakayama

/-! # Statements: Kottwitz's isomorphism for tori and the comparison map
("vs isocrystals", (3.4) and Proposition 3.2) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

universe u

/-- Kottwitz's isomorphism (3.4): for a `p`-adic field and a distinguished extension `𝓔`, there is
exactly one family with the properties of `IsKottwitzTorusFamily`, and for every torus `S` it
induces a bijection `X_*(S)_Γ → B(S)`: it is surjective, and two cocharacters have the same image
exactly when they differ by an element of `I X_*(S)`. -/
def KottwitzTorusStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] (E : DExtension F K),
    E.IsDistinguished (Local.invariant F K) →
      (∃ kappa : KottwitzTorusFamily E, IsKottwitzTorusFamily E kappa ∧
        ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (hS : IsTorus S.toGrp),
          Function.Surjective (kappa S hS) ∧
          ∀ y y' : Ylat F K S,
            kappa S hS y = kappa S hS y' ↔ y - y' ∈ augmentationImage (K := K) (𝟙 S)) ∧
      ∀ kappa kappa' : KottwitzTorusFamily E, IsKottwitzTorusFamily E kappa →
        IsKottwitzTorusFamily E kappa' → kappa = kappa'

/-- "vs isocrystals", Proposition 3.2: for a torus `S`, Kottwitz's isomorphism followed by the
comparison map `B(S) → H¹(u → W, S → S)` of (3.14) is `y ↦ y - N^⋄(y)` followed by Kaletha's
isomorphism `ι`. Concretely, let `[Z → S]` with `q : S → S̄` be an object of `𝒯`, `E = K^N` a
splitting field of `S` of degree `n`, and `ȳ ∈ X_*(S̄)` with `n ȳ = q_*(n y - N_{E/F}(y))`, so that
`ȳ = q_*(y - N^⋄(y))`. Then the image of `ι(ȳ) ∈ H¹(u → W, Z → S)` in `H¹(u → W, S → S)` is the
image of `y` under the comparison map. -/
def TorusComparisonStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] (W : UExtension F K)
    (E : DExtension F K) (f : W.carrier →* E.carrier) (hf : IsPushoutMap W E f)
    (iota : TorusFamily W) (kappa : KottwitzTorusFamily E),
    IsKalethaTorusFamily (Local.invariant F K) W iota → IsKottwitzTorusFamily E kappa →
    ∀ (X : TorusObject F) (hX : X.IsValid K) (y : Ylat F K X.S)
      (N : OpenNormalSubgroup (K ≃ₐ[F] K)), SplitsAt X.S N →
    ∀ (ybar : Ylat F K X.Sbar) (yt : YbarPlusTor (K := K) X.q),
      ((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) • ybar =
        latticeMap X.q (((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) • y - cocharacterNorm N y) →
      yt.val = YbarPlus.mk X.q ybar →
      schemeMap W X.z (𝟙 X.S.toGrp) (𝟙 X.S.toGrp) X.z (by simp) (iota X hX yt) =
        comparisonMap hf (𝟙 X.S.toGrp) (kappa X.S hX.isTorus y)

end Langlands.Endoscopy.Rigid
