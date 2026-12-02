# The proper Fourier kernel at source normalization

The theorem `sourceProperFourierKernel` proves
`SourceProperFourierKernelStatement`. Fix a closed matrix representation
`ρ`, a special vertex compact `K`, compact pictures `d r` that all use `K`,
and split-central quotient Haars `μR r` that are equal to
`sourceQuotientHaar` at `K`. Assume Fourier injectivity at source
normalization on all groups of relative rank strictly smaller than
`relativeRootRank i`. Then, for every `f` in the source-normalized
Schwartz space, `rationalSemistandardProperFourier … f = 0` holds exactly
when `f` lies in `rationalCuspidalSubmodule`. This is the constant-term
argument of Waldspurger, VIII.2.1, printed pp. 321–322. That argument
uses III.6 and the evaluation of VII.1.2.

## Data on the proper Levis

The special vertex witness for `K` yields `SpecialCompactProperties` for
`K`. For each semistandard index `p`, `semistandardLeviCompactTraceWithVertex`
gives the trace of `K` on the actual Levi model. It comes with the special
vertex witness for the inherited maximal split torus.
`RationalSemistandardLeviFourierData.ofSourceCompacts` turns this trace
into Fourier data on the Levi. These data have the following
normalizations:

- the Levi's ambient Haar is `RationalDynamicSource.ambientHaar` at the
  trace compact;
- the height is the original `rationalHeight ρ` restricted to the Levi;
- every inner compact picture is the trace compact;
- every inner split-central quotient Haar is `sourceQuotientHaar` at the
  trace compact.

## Applying the detection theorem

The proof applies `rationalSemistandardProperFourier_eq_zero_iff_mem_cuspidal`.
It uses `rationalCuspidalSemistandardComparison`, the modular normalization
`rationalSemistandardModularNormalization` and the Levi data above. That
theorem needs two further inputs.

1. **Analytic inputs.** Each proper component `t` needs the inputs of the
   direct VII.1.2 evaluation. `fourierAnalyticAt` supplies them for the
   orbit representative of `t`, whose square integrability is
   `orbitRepresentative_isSquareIntegrable`. It does so at the original
   compact `K`, with the Levi and radical measures `subgroupCompactOpenHaar`
   at `K` and the closed height restricted to the Levi.
2. **The zero case on smaller ranks.** Let `p` be proper and let its Levi
   have strictly smaller relative rank. Then the Levi Fourier transform
   is injective. This is the private lemma `leviFourier_injective_atSource`.
   Its proof unpacks the Levi data and rewrites the Levi's ambient Haar as
   `RationalDynamicSource.ambientHaar` at the trace compact. The restricted
   representation is closed by `isClosedSubgroup_restrict_semistandardLevi`.
   The proof then specializes the hypothesis
   `RationalStrictlyLowerRankSourceFourierInjectivityStatement` to the
   following data:
   - the Levi model, its inherited maximal split torus and the rank
     inequality;
   - the trace compact with its special vertex witness;
   - the restricted representation;
   - the inner compact pictures and source-normalized quotient Haars of
     the data, which hold by `rfl`.

   `fourierInjectivityStatement_iff` gives injectivity of the Fourier family
   from the resulting `FourierInjectivityStatement`. The proof unfolds
   `RationalSemistandardLeviFourierData.fourier` and reduces the projections
   of the unpacked data, including the instances on the source and target,
   to identify the Levi transform with that family.

Inside the detection theorem, the forward direction works as follows. If
the proper Fourier family of `f` vanishes, the Levi Fourier transform of
every translated constant term of `f` vanishes. By injectivity, each of
these constant terms is zero. The integral characterization of the
intrinsic cuspidal submodule then puts `f` in `rationalCuspidalSubmodule`.
The reverse direction applies `rationalSemistandardCuspidalProperFourierVanishing`
with the analytic inputs. The lower-rank hypothesis is used only through
the strict rank inequality.
