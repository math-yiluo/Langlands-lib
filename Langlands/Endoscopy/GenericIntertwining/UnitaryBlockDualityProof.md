# The pairing for opposite unitary blocks

`unitaryBlockDuality` proves `UnitaryBlockDualityStatement`. This is a p-adic parameter calculation for the scalar comparison of AGIKMS, Appendix A.6, Lemma A.6.1, in the unitary case. The proof uses a twisted trace pairing for the signed Asai blocks and induction of the mixed duality of `padicBlockDuality` for the induced mixed blocks.

## Signed Asai blocks

Write $H$ for the subgroup over the quadratic extension in $W_F\times\mathrm{SL}_2(\mathbb C)$ and $s$ for the outside lift with trivial Deligne coordinate. The given class equality supplies an invertible $g$ with
$$
g Z(a^{-1})=X(s^{-1}a s)^t g \qquad(a\in H).
$$
Put $q=X(s^2)^{-t}g$. The pairing of the two matrix spaces is
$$
(P,Q)\longmapsto \operatorname{tr}(P q Q g^t).
$$
It is perfect, since it is the trace duality `trDual` composed with the invertible change of coordinates $Q\mapsto qQg^t$.

For $x\in H$ write $A=X(x)$ and $B=X(sxs^{-1})$. The two multipliers for the action of $x^{-1}$ on the second matrix space are $C=Z(x^{-1})$ and $D=Z(sx^{-1}s^{-1})$. The displayed intertwining identity gives $qC=B^t q$ and $gD=A^t g$. Cyclicity of trace proves adjointness for $P\mapsto A P B^t$ and $Q\mapsto C Q D^t$.

Outside $H$, take $A=X(xs^{-1})$, $B=X(sx)$, $C=Z((sx)^{-1})$ and $D=Z((xs^{-1})^{-1})$. Now $qC=A^t g$ and $gD=B^t q$. Transposing the trace and cycling the factors proves adjointness for $P\mapsto A(\delta P^t)B^t$ and $Q\mapsto C(\delta Q^t)D^t$ with the same Asai sign $\delta$.

Write $\langle\,,\rangle$ for this pairing and $\mathrm{As}(X)$, $\mathrm{As}(Z)$ for the two signed Asai parameters `Tower.asaiL`. Through `flatten` and `asaiL_act` the two cases give
$$
\langle \mathrm{As}(X)(t)v,w\rangle=\langle v,\mathrm{As}(Z)(t^{-1})w\rangle
$$
for every $t$, which is the hypothesis of the adjointness lemma `ArtinBlocks.dual_of_adjoint` of the module `PadicBlockDualityProof`, opened here as a private declaration. That lemma evaluates adjointness at the geometric norm diagonal for Weil equivariance. On the upper unipotent subgroup of the Deligne factor, inversion sends $z$ to $-z$, so differentiation at zero gives adjointness with the negative monodromy. Biduality then gives the required orientation for the Artin pairs, which are duals of geometric pairs. This proves the first assertion of the statement.

## Induced mixed blocks

For a mixed block, take the duality for reversed mixed factors from `padicBlockDuality`, restrict it to the nested subgroup and induce it with `induceEquiv`. The coset evaluation pairing `PairInduction.dualInduction` of `InducedPairFactorsProof` identifies the induction of the dual with the dual of the induction, including its weighted monodromy.

## Assembly

Exchanging the two standard weights gives the opposite restricted coroot; this is the lemma `ArtinBlocks.opposite_weight` of `PadicBlockDualityProof`, also opened as a private declaration. Hence `UnitaryBlockPairs` applies at both $\chi-\chi'$ and $\chi'-\chi$. If $\chi'=-\chi$, the pairs at $\chi-\chi'$ and $\chi'-\chi$ are prescribed as the signed Asai pairs of the blocks at $\chi$ and $\chi'$, and the hypothesis on the standard blocks writes the block at $\chi'$ as a representative $Z$ of the conjugate dual class needed for the first assertion. Otherwise both pairs are prescribed as induced mixed pairs of reversed factors. In either case the dual of the first prescribed equivalence, the duality just proved and the inverse of the second prescribed equivalence compose to the required equivalence from the dual of the pair at $\chi-\chi'$ to the pair at $\chi'-\chi=-(\chi-\chi')$.
