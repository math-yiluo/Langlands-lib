# An equivalence criterion from the endomorphisms of a restriction

This module proves a criterion of Clifford theory for an irreducible representation that is both
a subrepresentation and a quotient of a representation \(\rho\) to be isomorphic to \(\rho\). The
criterion is a bound on the dimension of the endomorphisms of the restriction of \(\rho\) to a
normal subgroup. No finite dimension or admissibility is assumed of the representations
themselves.

The twist \(\sigma\otimes\chi\) is `Langlands.twist χ σ` (module
`Langlands.Representation.Twist.Definitions`).

## Setting

- \(G\) is a group and \(N\) a normal subgroup containing every commutator
  (`hcomm : ∀ x y, x * y * x⁻¹ * y⁻¹ ∈ N`).
- \(Z\) is a subgroup such that \(ZN\) (`Z ⊔ N`) is normal of finite index.
- \(\rho\) is a complex representation of \(G\) on \(V\) on which \(Z\) acts by a character
  \(\omega\) (`hω : ∀ z v, ρ z v = ω z • v`).
- \(\sigma\) is an irreducible complex representation of \(G\) on \(W\) with
  \(\sigma\cong\sigma\otimes\chi\) for every character \(\chi\) of \(G\) trivial on \(ZN\)
  (`htwist`).
- \(f:\sigma\to\rho\) and \(g:\rho\to\sigma\) are nonzero intertwiners.

## Results

- `bijective_of_finrank_restriction_end_le`: if \(\mathrm{End}_N(\rho|_N)\) is finite-dimensional
  and
  \[
  \dim\mathrm{End}_N(\rho|_N)\le[G:ZN],
  \]
  then \(f\) is bijective.
- `equivOfFinrankRestrictionEndLe` is \(f\) as an equivalence of representations
  \(\sigma\cong\rho\), and `equivOfFinrankRestrictionEndLe_apply` says that it acts as \(f\).

## Proof

Since \(\sigma\) is irreducible and \(f\neq0\), \(f\) is injective
(`Representation.IsIrreducible.injective_or_eq_zero`). Suppose \(f\) is not surjective.

The linear equivalence `restrictionIntertwiningMapEquivPi` (module
`Langlands.Representation.Clifford.RestrictionEndomorphismBound`) identifies
\(\mathrm{End}_N(\rho|_N)\) with
\[
\prod_{\chi\in(G/ZN)^\wedge}\mathrm{Hom}_G(\rho,\rho\otimes\chi^{-1}).
\]
Each factor is finite-dimensional, being the image of a finite-dimensional space under a
projection.

For a character \(\chi\) of \(G/ZN\), let \(\tilde\chi\) be its composite with the quotient map
(`supQuotientLift`). Then \(\tilde\chi^{-1}\) is trivial on \(ZN\), so `htwist` gives an
equivalence \(e_\chi:\sigma\cong\sigma\otimes\tilde\chi^{-1}\). The composite
\[
B_\chi = f\circ e_\chi\circ g
\]
lies in \(\mathrm{Hom}_G(\rho,\rho\otimes\chi^{-1})\); here \(f\) is regarded as an intertwiner
\(\sigma\otimes\tilde\chi^{-1}\to\rho\otimes\tilde\chi^{-1}\) (`Langlands.twistIntertwining`). Fix
\(v_0\) with \(g(v_0)\ne0\). Since \(e_\chi\) and \(f\) are injective, \(B_\chi(v_0)\ne0\). So every
factor has dimension at least one.

For \(\chi=1\) the factor also contains the identity of \(V\). The identity and \(B_1\) are
linearly independent (`LinearIndependent.pair_iff`). Suppose \(s\cdot\mathrm{id}+t B_1=0\). If
\(s=0\), evaluating at \(v_0\) gives \(t=0\). If \(s\ne0\), then every \(v\) equals
\(f\bigl(-s^{-1}t\,e_1(g(v))\bigr)\), so \(f\) is surjective, a contradiction. So the factor for
\(\chi=1\) has dimension at least two.

Adding up the factors,
\[
\dim\mathrm{End}_N(\rho|_N)\;\ge\;\#(G/ZN)^\wedge+1\;=\;[G:ZN]+1,
\]
where the number of characters of the finite abelian group \(G/ZN\) is its order
(`card_characters_eq`). This contradicts the hypothesis, so \(f\) is surjective.
