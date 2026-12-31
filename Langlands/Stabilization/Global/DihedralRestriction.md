# Restricting one projector from the general linear group

`DihedralRestrictionStatement` gives sufficient conditions for the
discrete coefficients in the split dihedral comparison to agree with
Labesse and Langlands, *L-indistinguishability for SL(2)*, pp. 762, 766,
773–775, Proposition 6.7. We use type (a) with determinant subgroup
$\{1\}$ and index one. This criterion is a deduction inspired by the
determinant orbit argument on p. 774. It concerns the discrete term
in the comparison of Arthur, *The Endoscopic Classification of
Representations*, §3.3, p. 143, (3.3.9)–(3.3.10).

## Hypotheses on restriction

Fix the ordinary discrete fibre at radius $t$ and class $c$.
`Restriction` identifies the adelic group with the determinant-one
subgroup of $\mathrm{GL}_2(\mathbb A_F)$ by a group embedding. It gives
a right translation invariant complex space of functions on the latter
group, invariant on the left by $\mathrm{GL}_2(F)$. There is a linear
map to the closed discrete fibre with dense range and kernel exactly
the functions vanishing on the determinant-one subgroup. This map
intertwines the actual discrete operator with integration of right
translates on the functions, using the Haar measure `Measure.haar`.
The intertwining condition is stated by existence of a representative
in the function space with the specified pointwise integral.

`Restriction.Translates` requires a character $\chi$ of the idèles of
square one, trivial on principal idèles, and a function $\Phi$ nonzero
at the identity and supported where $\chi(\det y)=1$. A test $p$ on
the subgroup acts on the function space by
$\phi\mapsto \ell(\phi)\Phi$, with $\ell(\Phi)=1$. For each tuple $b$
there is a matrix $g$ with $\chi(\det g)=\epsilon_b$, the product of
the displayed signs. When $\epsilon_b=1$, the determinant is required
to be the determinant of a rational matrix. Conjugation $x\mapsto
g^{-1}xg$ in the embedding is a measurable equivalence preserving
Haar measure. Pulling $p$ back by it gives a product test at the
specified level with local trace product $\delta_{b',b}$ on tuple $b'$.

## Conclusion

Assume trace class on the discrete fibre and the single-copy products
`CopyProducts` of `DihedralMultiplicity`. Let `Counts` give the sums
$m_b$ of multiplicity-space dimensions over the labelled parts. Then

$$
 m_b = (1+\epsilon_b)/2.
$$

This supplies the discrete multiplicity condition of `DihedralWeights`
when its hypotheses also hold. The existence of the function space,
its relation to the discrete fibre, and the projector and its conjugates
are hypotheses. The criterion makes no assertion that these data exist
for every dihedral class.
