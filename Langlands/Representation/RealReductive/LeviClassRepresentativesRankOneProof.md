# Finitely many Levi classes in a regular conjugacy class, split rank at most one: proof

`Langlands.RealReductive.leviClassRepresentativesRankOne R` proves
`LeviClassRepresentativesRankOneStatement R` (module `LeviClassRepresentativesRankOneStatement`):
if every θ-stable Cartan subalgebra of `R` has split rank at most one modulo `𝔞_G`, then for `R`
with connected real points, every parabolic pair `P = MAN` and every `g ∈ ⁰G` regular in `G`,
the `MA`-conjugacy classes of the elements of `MA` that are `⁰G`-conjugate to `g` have a finite
set of representatives.

## Proof

The proof is the term `fun _ => leviClassRepresentatives R`. The theorem
`leviClassRepresentatives` of the module `LeviClassRepresentativesProof` proves
`LeviClassRepresentativesStatement R` for every `R`, and its proof uses no bound on the split
rank: it works with a θ-stable conjugate of the Cartan subalgebra fixed by `g` and the
characteristic polynomials of a basis of `𝔞`, as described on the page of that module. The
hypothesis `R.HasSplitRankAtMostOne` is therefore not used.

## Source

The statement is the rank-one restriction of the finiteness used in Knapp, *Representation
Theory of Semisimple Groups: An Overview Based on Examples* (1986), §X.3, printed pp. 352–353, as
recorded on the page of `InducedCartanCharacterReductionStatement`. The proof follows the
general proof on the page of `LeviClassRepresentativesProof`.
