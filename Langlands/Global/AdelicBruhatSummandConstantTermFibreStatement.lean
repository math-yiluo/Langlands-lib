import Langlands.Global.AdelicStandardBruhatConstantTerm
import Langlands.Global.AdelicConstantTermSplitComponent
import Langlands.Global.AdelicIntertwiningElementaryChainStatement

/-! # Constant terms of the Bruhat summands along a smaller parabolic

Lapid (2011, §6, p.322): for standard parabolics `R ⊆ Q` and `P`, the constant term along `R` of
the summand `E^Q_{Q_w}(M(w, λ)φ_{P_w}, wλ)` of the constant term of `E_P(φ, λ)` along `Q`
(Proposition 4) is the sum of the summands `E^R_{R_s}(M(s, λ)φ_{P_s}, sλ)` of the constant term
along `R` over the `s ∈ _RΩ_P` with `ι_{Q,R}(s) = w`, where `ι_{Q,R} : _RΩ_P → _QΩ_P` is the
map induced by `R \ G / P → Q \ G / P`.

* `BruhatSummandConstantTermFibreStatement`: this formula for the standard Bruhat data of the
  Library, at sufficiently regular parameters, with the integrability of the constant-term
  integrands. This file states it and does not prove it. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Group.RelativeWeylIndexing StandardParabolicFamily

/-- **Constant terms of the Bruhat summands along a smaller parabolic** (Lapid 2011, §6, p.322).
Let `fam` be a standard parabolic family of `G` (with finite relative Weyl group), `P = P_I`,
`Q = P_{I_Q}` and `R = P_{I_R} ⊆ Q` standard parabolics, and `bQ`, `bR` standard Bruhat data for
the pairs `(P, Q)` and `(P, R)`: the indices `w : bQ.Index` and `s : bR.Index` are the minimal
representatives of the double cosets `W_Q w W_P` and `W_R s W_P` of the relative Weyl group. Let
`K` be a maximal compact subgroup of `G(𝔸)` with the Iwasawa property for the minimal standard
parabolic, and `φ` an automorphic form on `U_P(𝔸) M_P(F) \ G(𝔸)`.

Then there is `R₀` such that for every parameter `λ` of `P` with `B(Re λ, α) > R₀` for the roots
`α` of `A_P` in `U_P` (`IsRegularParameter` of the standard root presentation) and every
`w : bQ.Index`:

* the constant-term integrand along `R` of the summand `bQ.summand w φ λ` (the relative
  Eisenstein series `E^Q_{Q_w}(M(w, λ)φ_{P_w}, wλ)` as the sum over `Q_w(F) \ Q(F)`) is
  integrable on `U_R(F) \ U_R(𝔸)` at every point;
* its constant term along `R` is `∑ bR.summand s φ λ` over the indices `s : bR.Index` in the
  double coset `W_Q w W_P` (`doubleCoset`, formed with the Coxeter system of `bQ`), that is,
  over `ι_{Q,R}⁻¹(w)`. -/
def BruhatSummandConstantTermFibreStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
    [∀ L : StandardIndex F G fam.i fam.ν, Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left]
    (I Q R : StandardIndex F G fam.i fam.ν), R ≤ Q →
    ∀ (bQ : fam.StandardBruhatConstantTermData I Q) (bR : fam.StandardBruhatConstantTermData I R)
      (K : Subgroup (AdelicGroupPoints F G))
      (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K),
      IsMaximalCompactSubgroup F G K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
    ∀ φ : AdelicGroupPoints F G → ℂ,
      fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I φ →
      ∃ R₀ : ℝ, ∀ lam : ComplexCharacterParameter F (fam.P I),
        (fam.rootPresentation I).IsRegularParameter
          (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
          fam.maximalSplit.isSplitSubtorus.1 R₀ lam →
        ∀ w : bQ.Index,
          fam.HasIntegrableConstantTerm R (bQ.summand hKmin w φ lam) ∧
          fam.constantTerm R (bQ.summand hKmin w φ lam) =
            ∑ s ∈ Finset.univ.filter (fun s : bR.Index => s.val ∈
                doubleCoset bQ.system (fam.simpleRootsOfIndex Q) (fam.simpleRootsOfIndex I)
                  w.val),
              bR.summand hKmin s φ lam

end Langlands.Global
