# Detection by cuspidal data from the induction on standard block parabolics

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionReduction` works in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. Its main theorem

`generalLinearCuspidalDatumDetection_of_constantTerm
  (hA : GeneralLinearStandardBlockL2CuspidalityStatement)
  (hB : GeneralLinearCuspidalDatumConstantTermStatement) :
  GeneralLinearCuspidalDatumDetectionStatement`

proves the detection of the noncuspidal spectrum of `GL_{r+1}` by cuspidal data from two
propositions: that vanishing constant terms along all standard block parabolics imply
cuspidality in `L²` (module `Langlands.Automorphic.GeneralLinearStandardBlockL2CuspidalityStatement`),
and the induction step at one standard block parabolic (module
`Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermStatement`). It does not prove these
two propositions.

## Helper lemmas

- `cuspidalDatumShape_size_sub_one`: every ordered block shape `B` is
  `cuspidalDatumShape (fun j => B.size j - 1) h`, since the block sizes are positive.
- `sum_size_sub_one_add_one`: the sizes minus one of an ordered block shape of `n` satisfy
  `∑ j, (B.size j - 1 + 1) = n`, the size condition of `cuspidalDatumShape`.
- `standardBlockWeight_eq_zero_of_length_le_one`: for a shape with at most one block the weight
  `standardBlockWeight B.cuts` is identically zero, by `standardBlockWeight_on_index`.
- `one_lt_length_of_properRationalParabolic`: if a proper rational parabolic `P` of `GL_n` has
  the block parabolic of `B` as its subgroup functor, then `B` has at least two blocks. Otherwise
  the weight is zero, and `blockParabolic_eq_top_of_forall_le` (module
  `Langlands.Automorphic.GeneralLinearParabolicCuspidalComparisonProof`) makes the block parabolic
  the whole group, which contradicts properness.

## Proof of the main theorem

Let `y` be orthogonal to the packet spaces of all cuspidal data with `k > 1` blocks. By `hA` it
suffices to show `HasVanishingStandardBlockL2ConstantTerm F r y B` for every ordered block shape
`B` of `r + 1`. The proof is by strong induction on the number `m` of elements of `Fin r` outside
the cut set `B.cuts`. The shape with all cuts, whose block parabolic is the upper triangular Borel
subgroup, has `m = 0`, and every strict refinement of `B` has a smaller `m`.

Fix `B` and a proper rational parabolic `P` whose subgroup functor is the block parabolic of `B`.
Then `B` has more than one block (`one_lt_length_of_properRationalParabolic`), and
`B = cuspidalDatumShape d h` with `d j = B.size j - 1`. Apply `hB` to `d`:

- its first hypothesis, the vanishing along every shape `B'` with `B.cuts ⊂ B'.cuts`, is the
  induction hypothesis, because `(B'.cuts)ᶜ` has fewer elements than `(B.cuts)ᶜ`;
- its second hypothesis, orthogonality to the packet spaces of the data of shape `d`, is the
  hypothesis of the target with `k = B.length > 1`.

`hB` then gives the vanishing of the constant term along the block parabolic of `B`, in
particular along `P`.

## Relation to the literature

The induction runs over the standard parabolic subgroups from the Borel subgroup upwards, as in
the proof of the density of pseudo-Eisenstein series by Mœglin and Waldspurger (*Spectral
decomposition and Eisenstein series*, 1995, II.1.12, pp. 99–100, with I.3.4, pp. 45–47), which
yields the decomposition of `L²` along cuspidal data (J. Arthur, *Eisenstein series and the trace
formula*, 1979, Lemma 6, p. 257). For a vector orthogonal to the packets of all cuspidal data of
proper standard Levi subgroups, a minimal standard block parabolic with a nonzero constant term
cannot exist: the constant terms along the smaller standard block parabolics vanish, so the
induction step applies to it.
