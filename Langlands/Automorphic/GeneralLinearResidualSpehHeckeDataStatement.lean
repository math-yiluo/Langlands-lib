import Langlands.Automorphic.CuspidalSpectralPresentation
import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.Automorphic.LocalDeterminantCharacter
import Langlands.Global.HeckeNormPower
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Representation.Unramified.EigenvalueScaling

/-! # The spherical Hecke data of the Speh representations in the residual spectrum of `GL_n`

The unramified form of the residual spectrum theorem of Mœglin and Waldspurger. A noncuspidal
irreducible closed subrepresentation of canonical `L²([GL_{r+1}])` is a Speh representation
`(σ, m)` with `m > 1`, for a cuspidal `σ` of `GL_{d+1}` trivial on the positive split centre and
`m (d + 1) = r + 1`. At almost every finite place its spherical Hecke character is that of the
normalized Satake multiset `⨆ⱼ q^{-((m + 1)/2 - j)} · α`, `1 ≤ j ≤ m`, where `α` is the Satake
multiset of `σ`. Getz–Hahn, §10.8 and Theorem 10.8.1, give the split-centre formulation and the
Euler factors. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

universe uV

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.Unramified
open RestrictionSplitCentre

local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- A noncuspidal irreducible summand `P` of `L²([GL_{r+1}])` has, at almost every finite place,
the spherical Hecke data of a Speh representation `(σ, m)` with `m > 1`. The cuspidal `σ` is an
actual cuspidal realization `S` of `GL_{d+1}`, trivial on the positive split centre, with
`m (d + 1) = r + 1`. Outside the exceptional set of an actual spectral presentation `Q` of `S`,
the normalized Satake multiset of `P` is the sum over `j : Fin m` of the spectrum of `Q` scaled by
the uniformizer value of `‖·‖ ^ ((m + 1)/2 - (j + 1))`, which is
`q_p ^ (-((m + 1)/2 - (j + 1)))`. -/
def GeneralLinearResidualSpehHeckeDataStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ),
    let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
    let hG := isConnectedReductive_generalLinear F (Fin (r + 1))
    ∀ (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) P →
      ¬ P ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG →
      ∃ (m d : ℕ) (S : CuspidalOperatorRealization F d)
        (Q : CuspidalSpectralPresentation.{0, uV} S),
        1 < m ∧ m * (d + 1) = r + 1 ∧ CuspidalPairPoles.IsTrivialOnSplitCentre S ∧
        ∀ (p : Global.FinitePlace F) (hp : p ∉ Q.exceptional),
          ∃ (α : Eigenvalues (r + 1))
            (χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ),
            (α : Multiset ℂˣ) =
              ∑ j : Fin m, (Eigenvalues.scale
                ((HeckeCharacter.normPower F (((m : ℂ) + 1) / 2 - ((j : ℕ) + 1 : ℂ))).finiteUniformizerValue p)
                (Q.spectralSystem.eigenvalues p hp) : Multiset ℂˣ) ∧
            HasSphericalHeckeCharacterOn (canonicalL2LocalAction F r p) P χ ∧
            ∀ i : Fin (r + 2),
              χ (standardHeckeElement (CompletionPadic.padicField p) r i) =
                standardHeckeScalar (CompletionPadic.padicField p) α i

end Langlands.Automorphic.DiscreteHeckeIsolation
