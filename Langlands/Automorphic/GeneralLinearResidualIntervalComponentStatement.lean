import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataStatement
import Langlands.Global.GeneralLinearResidualIntervalHeckeSpectrum

/-! # Interval spectral components of the residual spectrum of `GL_n`

The spectral decomposition of Mœglin–Waldspurger (§II.3, Théorème and Corollaire) in the form
used at unramified places. A noncuspidal irreducible summand of canonical `L²([GL_{r+1}])` has a
nonzero component in the space attached to a family of intervals of a proper Levi subgroup. The
component is a continuous linear map to an `L²` space over the interval centre space. At almost
every finite place it carries the standard spherical Hecke operators to multiplication by the
standard scalars of the translated interval Satake parameters. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.Unramified
open RestrictionSplitCentre Langlands.Global.GeneralLinearResidual

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

private local instance intervalComponentLocalTopology {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : TopologicalSpace (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopology n
private local instance intervalComponentLocalTopologicalGroup {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : IsTopologicalGroup (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup n
private local instance intervalComponentLocalMeasurable {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : MeasurableSpace (FiniteLocalGL F n p) :=
  borel _
private local instance intervalComponentLocalBorel {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
private local instance intervalComponentLocalHaar {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (r : ℕ) :
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

/-- A noncuspidal irreducible summand `P` of `L²([GL_{r+1}])` has a nonzero interval spectral
component. There are `k > 0` intervals; interval `i` has length `m i > 0` and consists of
twists of an actual cuspidal realization `S i` of `GL_{d i + 1}`, trivial on the positive split
centre, with `∑ m i (d i + 1) = r + 1` and `∑ m i > 1` (a proper Levi subgroup). The component
is a continuous linear map `B` from `L²([GL_{r+1}])` to `L²` of an additive Haar measure on the
interval centre space with values in `ℓ²(ℕ)`, into which every separable fibre embeds. It is nonzero on `P`, and its kernel
in `P` is invariant. Outside the exceptional sets of actual spectral presentations `Q i`, the
interval Satake parameters `a i` are the Speh multisets of `Q i`. If a vector `x` of `P` fixed by
`GL_{r+1}(𝒪_p)` is an eigenvector of the standard spherical Hecke operators with the standard
scalars of a multiset `t`, then its component satisfies, almost everywhere on the centre space,
the same equations with the scalars of the translated interval parameters. -/
def GeneralLinearResidualIntervalComponentStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ),
    ∀ (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
          centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1)))) P →
      ¬ P ≤ canonicalFullAEL2CuspidalSubmodule F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
        centralSplitTorusCharacter parabolicDynamic (isConnectedReductive_generalLinear F (Fin (r + 1))) →
      ∃ (k : ℕ) (m d : Fin k → ℕ) (hsize : ∑ i, m i * (d i + 1) = r + 1)
        (S : ∀ i, CuspidalOperatorRealization F (d i))
        (Q : ∀ i, CuspidalSpectralPresentation.{0, 0} (S i))
        (dz : Measure (IntervalCentreSpace m (fun i => d i + 1)))
        (B : Lp ℂ 2 (canonicalMeasure F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))) →L[ℂ] Lp (lp (fun _ : ℕ => ℂ) 2) 2 dz),
        dz.IsAddHaarMeasure ∧ 0 < k ∧ (∀ i, 0 < m i) ∧ 1 < ∑ i, m i ∧
        (∀ i, CuspidalPairPoles.IsTrivialOnSplitCentre (S i)) ∧
        (∃ y ∈ P, B y ≠ 0) ∧
        (∀ g x, x ∈ P → B x = 0 →
          B (canonicalL2RightAction F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
          centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1))) g x) = 0) ∧
        ∀ (p : Global.FinitePlace F) (hp : ∀ i, p ∉ (Q i).exceptional),
          ∃ a : ∀ i, Fin (m i * (d i + 1)) → ℂˣ,
            (∀ i, ((Finset.univ : Finset (Fin (m i * (d i + 1)))).val.map (a i) : Multiset ℂˣ) =
              ∑ j : Fin (m i), (Eigenvalues.scale
                ((HeckeCharacter.normPower F
                  (((m i : ℂ) + 1) / 2 - ((j : ℕ) + 1 : ℂ))).finiteUniformizerValue p)
                ((Q i).spectralSystem.eigenvalues p (hp i)) : Multiset ℂˣ)) ∧
            ∀ (x : Langlands.fixedVectors (Langlands.smoothPart (canonicalL2LocalAction F r p))
                  (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r))
              (t : Eigenvalues (r + 1)),
              ((x : Langlands.smoothVectors (canonicalL2LocalAction F r p)) :
                  Lp ℂ 2 (canonicalMeasure F
                    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))) ∈ P →
              (∀ i : Fin (r + 2),
                smoothSphericalHeckeAction (canonicalL2LocalAction F r p)
                    (standardHeckeElement (CompletionPadic.padicField p) r i) x =
                  standardHeckeScalar (CompletionPadic.padicField p) t i • x) →
              ∀ i : Fin (r + 2), ∀ᵐ s ∂dz,
                standardHeckeScalar (CompletionPadic.padicField p)
                    (intervalEigenvalues m (fun i => d i + 1) hsize a
                      ((CompletionPadic.padicField p).canonicalTopologicalData.residueCardinality : ℝ)
                      s) i •
                  (B ((x : Langlands.smoothVectors (canonicalL2LocalAction F r p)) :
                    Lp ℂ 2 (canonicalMeasure F
                      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))) s =
                standardHeckeScalar (CompletionPadic.padicField p) t i •
                  (B ((x : Langlands.smoothVectors (canonicalL2LocalAction F r p)) :
                    Lp ℂ 2 (canonicalMeasure F
                      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))) s

end Langlands.Automorphic.DiscreteHeckeIsolation
