# The Harish-Chandra class of real Lie groups

`IsHarishChandraClass I` expresses the following conditions on a
finite-dimensional real Lie group `G`.

1. The radical of the real tangent Lie algebra at the identity equals its
   centre.
2. The group has finitely many connected components.
3. Each element acts by an inner automorphism on the complexified Lie algebra.
4. The connected analytic subgroup with Lie algebra
   \([\mathfrak g,\mathfrak g]\) has finite centre.

These are the conditions of Varadarajan, *Harmonic Analysis on Real Reductive
Groups*, Lecture Notes in Mathematics 576 (1977), Part II, §1.1, p. 16,
to which Bouaziz refers in §1.2, p. 576.
[Varadarajan, Part II](https://doi.org/10.1007/BFb0097814)
[Bouaziz (1994), §1.2](https://www.numdam.org/item/10.24033/asens.1701.pdf)

`ComplexGroupLieAlgebra I G` is obtained from the tangent Lie algebra by
scalar extension to \(\mathbb C\). `complexGroupAdjoint I g` is the scalar
extension of the derivative at the identity of \(x\mapsto gxg^{-1}\).
`HasInnerComplexAdjoint I` uses a basis of the complexification and expresses
membership in the connected complex adjoint group by a finite product of
matrix exponentials of \(\operatorname{ad} X\). Inverses of the generators
are the exponentials for \(-X\). Changing the basis conjugates every matrix
in the equality.

`identityComponentDerivedSubgroup G` takes the commutator subgroup of the
identity component and includes it in `G`. For the connected real Lie group
\(G^\circ\), this is the connected analytic derived subgroup. The finite-centre
condition concerns the centre internal to that subgroup.

## Groups preserving several Hermitian forms up to a common sign

Let \(G\) be the group of tuples of invertible complex matrices satisfying
\(g_i^*J_i g_i=\varepsilon J_i\) for a single
\(\varepsilon\in\{1,-1\}\), where the \(J_i\) are nondegenerate Hermitian forms
in finitely many factors. This is a closed Lie subgroup of the product of the
general linear groups. Its positive-sign subgroup is the product of the
connected groups \(U(p_i,q_i)\), so it is the identity component and has index
at most two. The Lie algebra is reductive. The connected derived subgroup is
the product of the \(SU(p_i,q_i)\), whose centres are finite.

In the identification of the complexified Lie algebra with
\(\prod_i\mathfrak{gl}_{p_i+q_i}(\mathbb C)\), the adjoint action of any tuple
is conjugation by its matrices, including tuples of negative sign. Each
invertible complex matrix admits a complex logarithm \(X_i\), and conjugation
by \(\exp X_i\) induces \(\exp(\operatorname{ad}X_i)\). An element centralizing
the identity component centralizes its complexified Lie algebra, so its
matrices are scalar. The centre of \(G\) is the product of its scalar unitary
subgroups and is compact. Thus the group conditions and the compact-centre
hypothesis in `HarishChandraTemperedCharacterDensityStatement` also cover the
case of two components when all signatures are balanced.
