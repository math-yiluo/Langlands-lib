# Evaluation on paired blocks

`Langlands.Endoscopy.Tempered.PfaffianBlocksStatement` fixes the
multiplicity of the alternating sum `pfaffianSum` for the extra even
orthogonal invariant used in the geometric approach to [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. The factor comes from permuting the pairs
and choosing an orientation in each one.

Over a field $F$, fix a bijection $e:J\times\{0,1\}\to I$ of finite sets.
Assume $A$ has zero entries between distinct pairs, and that the two
entries in each pair $j$ off the diagonal are $a_j$ in position $(0,1)$
and $-a_j$ in position $(1,0)$. The diagonal entries are arbitrary.
Then, with $n=|J|$,
$$
\operatorname{pfaffianSum}(e,A)=n!\,2^n\prod_{j\in J}a_j.
$$
