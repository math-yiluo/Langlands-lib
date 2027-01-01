# The character of a central translation

`factorLine` proves [`FactorLineStatement`](LocalPrincipalFactorLine.md).
For a fixed central parameter $A$, write $p_b=(1,\iota(b))$ for the point
of the split torus over the algebraic closure and $q=(A.\mathrm{param},1)$
for the dual cycle. The same character
$$
\chi_A(b)=\langle p_b,q\rangle_A^{-1}
$$
works for every pair of rows satisfying the root identifications and
pairing hypotheses of `CentralParameter.Compares`. These hypotheses
can be checked separately at each pair of corresponding entries.

1. `RootLine.AtRoot.value_eq` handles one common orbit. If it is symmetric,
   choose a Galois automorphism taking the representative to its negative.
   Invariance and oddness force its integer weight to vanish. Transport
   through the two field embeddings then gives the same
   [`rootArgument`](../SimultaneousTransfer/Bifactor.md) in the splitting
   field. In particular the type-two arguments $z+1$ and $(z^2-1)/a$
   agree with their respective counterparts at the other endpoint. Apply
   the common character there. On an asymmetric orbit both transported
   arguments belong to the root field, on which the character is trivial.
   `RootLine.Displays.deltaII_eq` reindexes both products by the common
   orbits and applies this equality term by term.
2. The rational point of the split torus defines a cycle because every
   Galois automorphism fixes the base field. The Weil character is also a
   cycle. Bilinearity on these cycles makes the inverse pairing
   `CentralParameter.character` multiplicative. It is continuous by the
   pairing hypothesis. Van Dantzig's theorem gives the nonarchimedean
   group structure needed by
   `RankinSelberg.isLocallyConstant_of_continuous_complex_character`.
   Equality of the underlying complex values gives equality of units.
3. `CentralParameter.Restricts.deltaImp_eq` removes the geometric boundary
   by `Pairing.change_left`. For the supplied maps $f,g$ and dual cycle $d$,
   [naturality](../Principal/TorusComplex.md) gives
   $\langle f_*p_b,d\rangle=\langle p_b,g_*d\rangle_A$ with $g_*d=q$.
   Taking inverses gives `PairingTerm.deltaImp`. For the old match $x$
   and the new match $y$, `CentralParameter.Compares.factor_eq` computes
   $$
   \Delta(y)\Delta(x)^{-1}
     = \Delta_{II}(y)\Delta_{II}(x)^{-1}\Delta_{\rm imp}(y,x)
     = \chi_A(b).
   $$
   The second equality uses the root product comparison from step 1.
4. Each row factor is a unit. Its specified zero extension therefore
   forces the corresponding point to be on the matching locus. Apply
   the comparison to these two actual matches, evaluate both extensions
   there, and commute the common `twistRoot` past the character. Thus
   $T.\mathrm{factor}(e(i))=\chi_A(b)R.\mathrm{factor}(i)$ for each
   source entry $i$. This also covers an empty source.
