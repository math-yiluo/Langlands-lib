# Proof of geometric localization

`Langlands.Stabilization.Geometric.localization` proves
`LocalizationStatement` from `Langlands.Stabilization.Geometric.Localization`.
It makes explicit the variation of test functions in the proof of
Lemma 7.2 of James Arthur, *A stable trace formula I. General expansions*,
§7, pp. 95–97, with the support convention of §1, pp. 15–17. Besides Mathlib
and the definitions entering the statement, the proof uses only
`Admissible.mono` and `DistributionBasis.admissibleΓ_of_transfer` from
`Langlands.Stabilization.Geometric.AdmissibleTests`. Each clause of the
statement is a private lemma of the module; the sections below follow them
in order.

## Support

Expand a distribution in `D.U p` in the invariant basis `D.A p`. Each basis
vector `D.A p i` is supported over the semisimple class
`D.semisimple ⟨p, i⟩`, which belongs to `p` (`D.liesOver`), so the finitely
many classes in its support condition lie in `ζ.locus V p`. A test whose
support misses the locus therefore kills every vector of the expansion, and
hence the distribution.

## Finiteness and flattening

The support of a single test is bounded, by the one-element set of tests.
By `D.FiniteOnSupports d`, only finitely many parts with `d p ≠ 0` have a
locus meeting it; call this finite set `s`. By the support clause, every
part with a nonzero evaluation lies in `s`. In any family of bases `B`, a
nonzero summand at `⟨p, j⟩` has a nonzero coordinate, so `d p ≠ 0`, and a
nonzero value of `B p j` on the test, so the support meets the locus of `p`;
hence it lies in the finite dependent sum over `s` of the coordinate
supports. Replacing both `finsum`s by sums over these finite bounds and
applying `Finset.sum_sigma` proves the expansion. The argument bounds the
individual summands directly, so it does not depend on the absence of
cancellation within a part.

## Admissibility

Each semisimple class `s` in a part `p` lies in `ζ.locus V p`: the class
itself has semisimple class `s`, since its semisimple representative is its
own semisimple part, with unipotent component one. The class is nonempty,
since it contains its representative, and
by `ζ.WeylConstant V` every point of the locus has the Weyl tuple of a point
of the class, so the class and the locus have the same image under the Weyl
tuple map. This proves the equivalence for invariant indices. For an
extended index `⟨p, j⟩`, the transfer row is the embedding of the coordinates
of `D.B p j` in the basis `D.A p`; since `D.B p j ≠ 0`, its support is
nonempty and consists of indices over `p`. One index gives admissibility of
the locus from admissibility of the row by
`DistributionBasis.admissibleΓ_of_transfer` and the invariant case; all
indices together show that the semisimple part of the row lies in the locus,
which gives the converse.

The same Weyl tuple argument shows that if an admissible test support meets
the locus of a part, then that locus is admissible: the tuples of all points
of the locus equal the tuple of a common point of the support.

## Isolation

Fix a range, a family `d` with `D.FiniteOnSupports d`, an allowed part `p`
and a test `f`. Local variation supplies a bounded set `X`, and local
finiteness a finite set `s` of parts with `d q ≠ 0` whose locus meets `X`.
Interpolate on the finite set of invariant indices `⟨q, i⟩` with `q` in
`insert p s` and `i` in the coordinate support of `d q` in `D.A q`. The
resulting test `g` lies in the range, has support in `X`, is stably null
when `f` is, and satisfies `D.blockSum d g = (d p).val f`: the part `p`
contributes `(d p).val f` by the expansion in `D.A p`, the other parts of
`s` contribute zero by the interpolation conditions, and the remaining parts
contribute zero because either `d q = 0` or the locus of `q` misses `X`.

## Detection

Let `N` be the whole test space or the subspace `D.stablyNull`. If the sum
vanishes on every test in the range and in `N`, isolation applied to a test
in `N` gives a test in the range and in `N` whose sum is `(d p).val f`, so
`N` lies in the kernel of `d p` for each allowed part. Conversely, on a test
in the range, a part whose locus misses its support contributes zero by the
support clause, and a part whose locus meets it is allowed: trivially in
the orbital range, and by the admissibility argument above in the elliptic
range. For `N` the whole space this is the vanishing criterion. For `N`
equal to `D.stablyNull`, `D.StableSpan` identifies the distributions
vanishing on stably null tests with the span of the stable basis vectors,
and `Module.Basis.mem_span_image` turns this into the vanishing of the
coordinates of `d p` in `D.B p` outside `D.Δ`.
