import Langlands.Automorphic.GeneralLinearCuspidalDatumPacket
import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataStatement
import Langlands.Global.GeneralLinearResidualIntervalHeckeSpectrum

/-! # Interval spectral components of the packet space of one cuspidal datum of `GL_n`

The spectral decomposition of Mœglin–Waldspurger (§II.3) of the packet space of one cuspidal
datum, in the form used at unramified places: a vector of canonical `L²([GL_{r+1}])` that is
not orthogonal to the packet space of the datum has a nonzero component attached to a
grouping of the blocks of the datum into intervals. The component is a continuous linear map to
an `L²` space over the interval centre space, its kernel is invariant, and at almost every
finite place it carries spherical Hecke eigenvectors to fields satisfying the eigenvalue
equations of the translated interval Satake parameters. -/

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

private local instance datumComponentLocalTopology {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : TopologicalSpace (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopology n
private local instance datumComponentLocalTopologicalGroup {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : IsTopologicalGroup (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup n
private local instance datumComponentLocalMeasurable {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : MeasurableSpace (FiniteLocalGL F n p) :=
  borel _
private local instance datumComponentLocalBorel {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
private local instance datumComponentLocalHaar {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (r : ℕ) :
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

/-- Let `k` blocks of sizes `d j + 1` with cuspidal realizations `S j`, each trivial on the
positive split centre of its block, form a cuspidal datum of `GL_{r+1}`. Let `y` be a vector of
canonical `L²([GL_{r+1}])` that is not orthogonal to the packet space of the datum. Then there is
a grouping of the blocks into `l` intervals: `e` identifies the pairs `(i, u)` with
`u < m i` with the blocks, all blocks of interval `i` have the size of its labelling block
`c i`, which belongs to the interval, and interval `i` has label `S (c i)` and length `m i`.
There are actual spectral presentations `Q i` of the labels, an additive Haar measure on the
interval centre space, and a continuous linear map `B` from `L²([GL_{r+1}])` to `L²` of that
measure with values in `ℓ²(ℕ)`, such that `B y ≠ 0` and the kernel of `B` is invariant under
right translation. Outside the exceptional sets of the `Q i`, the interval Satake parameters
`a i` are the Speh multisets of `Q i`. If a vector `x` fixed by `GL_{r+1}(𝒪_p)` is an eigenvector
of the standard spherical Hecke operators with the standard scalars of a multiset `t`, then its
component satisfies, almost everywhere on the centre space, the same equations with the scalars
of the translated interval parameters. -/
def GeneralLinearCuspidalDatumIntervalComponentStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r k : ℕ)
    (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = r + 1) (S : ∀ j, CuspidalOperatorRealization F (d j)),
    (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
    ∀ y : Lp ℂ 2 (canonicalMeasure F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))),
      (∃ v ∈ cuspidalDatumPacketSpace F r d hd S, inner ℂ v y ≠ 0) →
      ∃ (l : ℕ) (m : Fin l → ℕ) (c : Fin l → Fin k) (e : (Σ i, Fin (m i)) ≃ Fin k)
        (hsize : ∑ i, m i * (d (c i) + 1) = r + 1)
        (Q : ∀ i, CuspidalSpectralPresentation.{0, 0} (S (c i)))
        (dz : Measure (IntervalCentreSpace m (fun i => d (c i) + 1)))
        (B : Lp ℂ 2 (canonicalMeasure F
            (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))) →L[ℂ]
          Lp (lp (fun _ : ℕ => ℂ) 2) 2 dz),
        dz.IsAddHaarMeasure ∧ (∀ i, ∃ u, e ⟨i, u⟩ = c i) ∧ (∀ i u, d (e ⟨i, u⟩) = d (c i)) ∧
        B y ≠ 0 ∧
        (∀ g x, B x = 0 →
          B (canonicalL2RightAction F
            (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
            centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1))) g x) =
            0) ∧
        ∀ (p : Global.FinitePlace F) (hp : ∀ i, p ∉ (Q i).exceptional),
          ∃ a : ∀ i, Fin (m i * (d (c i) + 1)) → ℂˣ,
            (∀ i, ((Finset.univ : Finset (Fin (m i * (d (c i) + 1)))).val.map (a i) :
                Multiset ℂˣ) =
              ∑ j : Fin (m i), (Eigenvalues.scale
                ((HeckeCharacter.normPower F
                  (((m i : ℂ) + 1) / 2 - ((j : ℕ) + 1 : ℂ))).finiteUniformizerValue p)
                ((Q i).spectralSystem.eigenvalues p (hp i)) : Multiset ℂˣ)) ∧
            ∀ (x : Langlands.fixedVectors (Langlands.smoothPart (canonicalL2LocalAction F r p))
                  (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r))
              (t : Eigenvalues (r + 1)),
              (∀ i : Fin (r + 2),
                smoothSphericalHeckeAction (canonicalL2LocalAction F r p)
                    (standardHeckeElement (CompletionPadic.padicField p) r i) x =
                  standardHeckeScalar (CompletionPadic.padicField p) t i • x) →
              ∀ i : Fin (r + 2), ∀ᵐ s ∂dz,
                standardHeckeScalar (CompletionPadic.padicField p)
                    (intervalEigenvalues m (fun i => d (c i) + 1) hsize a
                      ((CompletionPadic.padicField p).canonicalTopologicalData.residueCardinality :
                        ℝ) s) i •
                  (B ((x : Langlands.smoothVectors (canonicalL2LocalAction F r p)) :
                    Lp ℂ 2 (canonicalMeasure F
                      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
                        (CommRingCat.of F))))) s =
                standardHeckeScalar (CompletionPadic.padicField p) t i •
                  (B ((x : Langlands.smoothVectors (canonicalL2LocalAction F r p)) :
                    Lp ℂ 2 (canonicalMeasure F
                      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
                        (CommRingCat.of F))))) s

end Langlands.Automorphic.DiscreteHeckeIsolation
