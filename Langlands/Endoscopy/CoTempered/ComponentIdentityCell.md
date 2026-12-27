# The identity cell in a nested parabolic

This is an internal geometric step for the opposite induction comparison
motivated by AGIKMS, Appendix B, Theorem B.2.3(5) and Proposition B.3.2(2a).
It explains why the identity representative can carry the
[prescribed longest term](ComponentCellAssembly.md).

Take [opposed charts](ComponentOpposedCharts.md) with standard projection
$i:P\to L$, opposite projection $p:Q\to L$, outer radical $N$, and a
continuous splitting of $i$. Let $s$ be a stable target face and $t$ a
face of the inducing Levi. Suppose

$$
 P_s=i^{-1}(P'_t),\qquad U_s=i^{-1}(U'_t),\qquad M_s\le Q,
$$

where the preimages are viewed inside the ambient group. With the compact
left quotient by $P_s$, closedness of $P_s$, continuity of its projection
and compact subgroup containment for both radicals as in the Lean statement,
`Opposed.atLongest` gives `CellData.AtFace` for `I.longestData C' 1 t`.
The argument is for the identity cell. Identifying it with a Weyl index is a
separate condition on the indexing of double cosets.

The proof first treats data `X` with these properties in `IdentityFace`.
The target Levi is its own stabilizer at the Levi level because $M_s\le Q$.
Thus the refinement is all of $P_s$, and the representative $1$ admits
the trivial correction under the component involution.

The radical image is $p(Q\cap U_s)=U'_t$. For the reverse inclusion, lift an
element of $U'_t$ by the splitting of $i$ and project its lift to $P\cap Q$
along $N$. This keeps the same $i$-value since $i$ kills $N$, and the two
projections agree on $P\cap Q$.

On $M_s$ the source point is the identity inclusion into $Q$. The relative
character on $P_s$ equals the factor of the stable cell there, and
`Opposed.convert` converts the opposite character into the standard one
since $N\le U_s$. Finally [`atFaceOfLevi`](ComponentRadical.md) extends
these point and scalar comparisons to $P_s$. The point comparison is
modulo $U'_t$, and the scalar comparison uses positivity and smoothness.
