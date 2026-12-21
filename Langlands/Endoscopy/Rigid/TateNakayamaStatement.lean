import Langlands.Endoscopy.Rigid.TateNakayama

/-! # Statements: the isomorphism `Ȳ_{+,tor} → H¹(u → W)` for tori
(Kaletha 2016, Fact 4.1, §4.2, Theorem 4.8) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Fact 4.1, first assertion: for a level whose field splits `S̄`, every class of `Ȳ_{+,tor}`
has a representative killed by the norm `N_{E/F}`, and every element of `Ȳ` killed by the norm
has torsion class in `Ȳ_+`. -/
def YbarPlusTorNormStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsGalois F K] (X : TorusObject F),
    X.IsValid K → ∀ i : Level F K,
    (∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K X.Sbar, LocalDuality.torusAction F K X.Sbar σ m = m) →
    (∀ y : YbarPlusTor (K := K) X.q, ∃ ybar : Ylat F K X.Sbar,
      YbarPlus.mk X.q ybar = y.val ∧
        ∑ τ : i.Quot, LocalDuality.torusAction F K X.Sbar (Quotient.out τ) ybar = 0) ∧
    ∀ ybar : Ylat F K X.Sbar,
      ∑ τ : i.Quot, LocalDuality.torusAction F K X.Sbar (Quotient.out τ) ybar = 0 →
        YbarPlus.mk (K := K) X.q ybar ∈ Submodule.torsion ℤ (YbarPlus (K := K) X.q)

/-- §4.2: there is at most one family of isomorphisms
`Ȳ_{+,tor}(Z → S) → H¹(u → W, Z → S)` with the properties of `IsKalethaTorusFamily` (natural,
equal to Tate–Nakayama for `Z = 1`, lifting (4.2)). -/
def TorusIsomorphismUniquenessStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iota iota' : TorusFamily W, IsKalethaTorusFamily inv W iota →
      IsKalethaTorusFamily inv W iota' →
      ∀ (X : TorusObject F) (hX : X.IsValid K) (y : YbarPlusTor (K := K) X.q),
        iota X hX y = iota' X hX y

/-- Theorem 4.8: for the canonical extension there is a family of isomorphisms of abelian groups
`ι : Ȳ_{+,tor}(Z → S) → H¹(u → W, Z → S)`, natural in `[Z → S] ∈ 𝒯`, equal to the
Tate–Nakayama isomorphism for `Z = 1` and lifting the map (4.2) to `Hom(u, Z)^Γ`. -/
def TorusIsomorphismExistenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
    ∀ (W : UExtension F K), W.IsCanonical inv →
    ∃ iota : TorusFamily W, IsKalethaTorusFamily inv W iota

end Langlands.Endoscopy.Rigid
