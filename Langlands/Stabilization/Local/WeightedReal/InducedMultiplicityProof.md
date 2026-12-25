# Proof of the uniform compact type bound for induced representations

`inducedMultiplicity` proves `InducedMultiplicityStatement` from
`Langlands.Stabilization.Local.WeightedReal.InducedMultiplicity`, the
estimate on compact type multiplicities used for the smooth weighted
characters of Waldspurger, *La formule des traces locale tordue*, §§2.7
and 5.4, and Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, V.1.2. The proof first bounds the multiplicities of a
unitary representation of finite length, then transfers the bound to every
normalized induction. The first step is the private lemma `multiplicity`,
stated for an arbitrary real reductive group; it is applied to the zero
Levi \(M_0\) of the parabolic pair.

## Decomposition into irreducible unitary subspaces

Let \(\pi\) be a unitary Hilbert representation of a real reductive group
with maximal compact subgroup \(K\), admissible at \(K\), whose
Harish-Chandra module has finite length. Of finite length the proof uses
only the descending chain condition on the jointly stable subspaces of the
Harish-Chandra module, the first component of `GKModule.HasFiniteLength`.
With unitarity and admissibility this is the hypothesis of
`unitaryFiniteLengthDecomposition`, which gives finitely many closed
invariant subspaces \(W_1,\ldots,W_n\) of the Hilbert space, pairwise
orthogonal, each irreducible as a subrepresentation, whose sum is the whole
space.

Each \(W_i\) is closed, hence complete, and `restrictAction` restricts
\(\pi\) to it. The restricted action is jointly continuous, because \(\pi\)
is and the inclusion of \(W_i\) is continuous. It preserves the inner
product by `restrictAction_inner`. It is topologically irreducible:
\(W_i\neq 0\), and `restrictAction_irreducible` turns the minimality of
\(W_i\) among closed invariant subspaces into irreducibility of the
restriction.

## Multiplicity in each summand

Fix \(d\) and a continuous homomorphism
\(\tau\colon K\to M_d(\mathbb C)\) that is irreducible as a
representation. For each \(i\) let \(L_i=\operatorname{Hom}_K(\tau,W_i)\)
be the space of intertwiners `intertwiners` of the restricted action. The
group carries its matrix realization, a topological embedding with
star-polar image in which \(K\) is the preimage of the unitary group.
`finrank_intertwiners_le_of_isStarPolar`, applied to this realization and
to the irreducible unitary restriction to \(W_i\), shows that \(L_i\) is
finite-dimensional with \(\dim L_i\le d\).

## Injectivity of projection on intertwiners

Let \(A=\operatorname{Hom}_K(\tau,\pi)\). The norm of \(\pi(g)x\) equals the
norm of \(x\), by unitarity, so the orthogonal projection \(p_i\) onto the
invariant subspace \(W_i\) commutes with every \(\pi(g)\)
(`starProjection_map_comm`). For \(T\in A\) the composite \(p_i\circ T\)
is therefore again an intertwiner, now with values in \(W_i\). This gives a
linear map \(A\to L_i\) for each \(i\) and so a linear map
\[
 A\longrightarrow \prod_{i=1}^n L_i,\qquad T\longmapsto (p_i\circ T)_i .
\]

It is injective. If every \(p_i\circ T\) vanishes, then for each vector
\(x\) the vector \(y=Tx\) has \(p_iy=0\), so \(y\) is orthogonal to every
\(W_i\). The private lemma `separates` concludes: the orthogonal complement
of \(y\) contains every \(W_i\), hence their sum, which is the whole space,
so \(y\) is orthogonal to itself and \(y=0\). Thus \(T=0\).

## Dimension bound

Admissibility of \(\pi\) at \(K\) gives that \(A\) is finite-dimensional.
The product of the \(L_i\) is finite-dimensional of dimension
\(\sum_i\dim L_i\le nd\), so injectivity gives \(\dim A\le nd\). This is
`HasKTypeMultiplicityBound` for \(\pi\) with the constant \(n\), the number
of summands, which does not depend on \(\tau\).

## Transfer to normalized induction

`inducedMultiplicity` applies `multiplicity` to the unitary representation
\(\sigma\) of \(M_0\), whose admissibility and finite length are the two
components of `IsAdmissibleFinite`. This gives the bound for \(\sigma\) with
some constant \(n\). For each complex exponent \(\nu\),
`ParabolicPair.isAdmissible_normalizedInduction` transfers admissibility of
\(\sigma\) at the maximal compact subgroup of \(M_0\) to admissibility of
the normalized induction at \(K\), and
`ParabolicPair.hasKTypeMultiplicityBound_normalizedInduction` transfers the
bound with the same constant \(n\). Both results are proved in
`Langlands.Representation.RealReductive.InductionFrobenius` from the
Frobenius reciprocity bound
\(\dim\operatorname{Hom}_K(\tau,\operatorname{Ind}_P(\sigma\otimes e^\nu))
\le\dim\operatorname{Hom}_{K\cap M_0}(\tau|_{K\cap M_0},\sigma)\) in the
compact picture (Knapp 1986, proof of Proposition 8.4). The restriction of
\(\tau\) to \(K\cap M_0\) need not be irreducible; the bound for \(\sigma\)
on irreducible compact types extends to it with the same constant, and
\(\dim\tau|_{K\cap M_0}=d\). No unitarity of the induced representation is
used, so \(\nu\) need not lie on the imaginary axis.
