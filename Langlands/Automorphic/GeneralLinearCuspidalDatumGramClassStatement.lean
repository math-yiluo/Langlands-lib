import Langlands.Automorphic.GeneralLinearCuspidalDatumIntervalComponentStatement
import Langlands.Analysis.PositiveKernelHilbert

/-! # Gram classes of the packet space of one cuspidal datum of `GL_n`

The spectral decomposition of Mœglin–Waldspurger (§II.3) of the packet space of one cuspidal
datum, written through Gram matrices. The packet space lies in the closed span of finitely or
infinitely many families of vectors, one family for each class. The closed span of each family
is invariant under right translation. The Gram matrix of each family is the integral, over the
interval centre space of a grouping of the blocks into intervals, of a measurable field of
positive semidefinite kernels. Each family is closed under the orthogonal projections to the
vectors fixed by `GL_{r+1}(𝒪_p)`. At almost every finite place it is closed under the standard
spherical Hecke operators, and the kernel rows of a Hecke image are the rows of the original
vector multiplied by the conjugate Hecke scalars of the translated interval parameters. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.Unramified Langlands.Analysis
open RestrictionSplitCentre Langlands.Global.GeneralLinearResidual

private local instance gramClassIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance gramClassLocallyOfFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

private local instance gramClassLocalTopology {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : TopologicalSpace (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopology n
private local instance gramClassLocalTopologicalGroup {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : IsTopologicalGroup (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup n
private local instance gramClassLocalMeasurable {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : MeasurableSpace (FiniteLocalGL F n p) :=
  borel _
private local instance gramClassLocalBorel {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
private local instance gramClassLocalHaar {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (r : ℕ) :
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

/-- Let `k` blocks of sizes `d j + 1` with cuspidal realizations `S j`, each trivial on the
positive split centre of its block, form a cuspidal datum of `GL_{r+1}`. There are a type `Ω`
of classes and families `f ω : ℕ → L²([GL_{r+1}])` such that the packet space of the datum lies
in the closed span of all the `f ω n`, and for every class `ω`:

* every right translate of every `f ω n` lies in the closed span of the `f ω n`;
* for every finite place `p` and every `n` some `f ω n₀` is the orthogonal projection of
  `f ω n` to the vectors fixed by `GL_{r+1}(𝒪_p)`: it is fixed, and `f ω n - f ω n₀` is
  orthogonal to every fixed vector;
* there are a grouping of the blocks into `l` intervals (`m`, `c`, `e`, `hsize` as in
  `GeneralLinearCuspidalDatumIntervalComponentStatement`), actual spectral presentations `Q i`
  of the labels, an additive Haar measure `dz` on the interval centre space, and a field `K` of
  positive semidefinite kernels on `ℕ` with measurable entries and integrable diagonal, with
  `⟪f ω i, f ω j⟫ = ∫ K z i j dz`;
* at every finite place `p` outside the exceptional sets of the `Q i` there are interval
  Satake parameters `a i` with the Speh multisets of the `Q i`, such that the image of every
  `f ω n` fixed by `GL_{r+1}(𝒪_p)` under every standard spherical Hecke operator `T_i` is some
  `f ω n'`, and almost everywhere `K z n' j` is the conjugate of the Hecke scalar of the
  translated interval parameters at `z` times `K z n j`, for every `j`. -/
def GeneralLinearCuspidalDatumGramClassStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r k : ℕ)
    (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = r + 1) (S : ∀ j, CuspidalOperatorRealization F (d j)),
    (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
    ∃ (Ω : Type) (f : Ω → ℕ → Lp ℂ 2 (canonicalMeasure F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))),
      cuspidalDatumPacketSpace F r d hd S ≤
        (Submodule.span ℂ (⋃ ω, Set.range (f ω))).topologicalClosure ∧
      ∀ ω : Ω,
        (∀ g n, canonicalL2RightAction F
            (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
            centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1))) g
            (f ω n) ∈ (Submodule.span ℂ (Set.range (f ω))).topologicalClosure) ∧
        (∀ (p : Global.FinitePlace F) (n : ℕ), ∃ n₀ : ℕ,
          f ω n₀ ∈ Langlands.fixedVectors (canonicalL2LocalAction F r p)
            (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r) ∧
          ∀ w ∈ Langlands.fixedVectors (canonicalL2LocalAction F r p)
              (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r),
            inner ℂ (f ω n - f ω n₀) w = 0) ∧
        ∃ (l : ℕ) (m : Fin l → ℕ) (c : Fin l → Fin k) (e : (Σ i, Fin (m i)) ≃ Fin k)
          (hsize : ∑ i, m i * (d (c i) + 1) = r + 1)
          (Q : ∀ i, CuspidalSpectralPresentation.{0, 0} (S (c i)))
          (dz : Measure (IntervalCentreSpace m (fun i => d (c i) + 1)))
          (K : IntervalCentreSpace m (fun i => d (c i) + 1) → PositiveKernel ℕ),
          dz.IsAddHaarMeasure ∧ (∀ i, ∃ u, e ⟨i, u⟩ = c i) ∧ (∀ i u, d (e ⟨i, u⟩) = d (c i)) ∧
          (∀ i j, Measurable fun z => K z i j) ∧ (∀ n, Integrable (fun z => K z n n) dz) ∧
          (∀ i j, inner ℂ (f ω i) (f ω j) = ∫ z, K z i j ∂dz) ∧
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
                (n : ℕ),
                ((x : Langlands.smoothVectors (canonicalL2LocalAction F r p)) :
                    Lp ℂ 2 (canonicalMeasure F
                      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
                        (CommRingCat.of F)))) = f ω n →
                ∀ i : Fin (r + 2), ∃ n' : ℕ,
                  ((smoothSphericalHeckeAction (canonicalL2LocalAction F r p)
                      (standardHeckeElement (CompletionPadic.padicField p) r i) x :
                      Langlands.smoothVectors (canonicalL2LocalAction F r p)) :
                    Lp ℂ 2 (canonicalMeasure F
                      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
                        (CommRingCat.of F)))) = f ω n' ∧
                  ∀ᵐ z ∂dz, ∀ j, K z n' j =
                    conj (standardHeckeScalar (CompletionPadic.padicField p)
                      (intervalEigenvalues m (fun i => d (c i) + 1) hsize a
                        ((CompletionPadic.padicField p).canonicalTopologicalData.residueCardinality :
                          ℝ) z) i) * K z n j

end Langlands.Automorphic.DiscreteHeckeIsolation
