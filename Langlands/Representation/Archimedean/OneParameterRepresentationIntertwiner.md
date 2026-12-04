# Integrating intertwiners along one-parameter subgroups

A linear map that intertwines the derivatives of two group representations along a one-parameter subgroup intertwines the representations on the whole subgroup. The derivatives are only required in the weak sense used by the Library's coefficient systems: every matrix coefficient \(t\mapsto\ell(\rho(\gamma(t))v)\) is differentiable at \(0\). No topology on the group and no continuity of the representations is assumed.

## Declarations

In the namespace `Langlands.Archimedean`.

- `intertwines_oneParameter_of_derivatives`: let \(G\) be a group, \(\rho\) and \(\sigma\) complex representations of \(G\) on \(V\) and \(W\) with \(V\) finite-dimensional, and \(\gamma\colon\mathbb R\to G\) a homomorphism (\(\gamma(0)=1\), \(\gamma(s+t)=\gamma(s)\gamma(t)\)). Let \(A\in\operatorname{End}V\) and \(B\in\operatorname{End}W\) be such that for all vectors \(v\) and linear functionals \(\ell\), the function \(t\mapsto\ell(\rho(\gamma(t))v)\) has derivative \(\ell(Av)\) at \(0\), and likewise for \(\sigma\) and \(B\). If a linear map \(e\colon V\to W\) satisfies \(eA=Be\), then \(e\rho(\gamma(t))=\sigma(\gamma(t))e\) for every \(t\in\mathbb R\).

## Proof

- Derivative at every point. Since \(\rho(\gamma(t))=\rho(\gamma(s))\rho(\gamma(t-s))\), the hypothesis at \(0\) applied to the functional \(\ell\circ\rho(\gamma(s))\) gives the derivative \(\ell(\rho(\gamma(s))Av)\) at \(t=s\).
- Defect equation. For a functional \(\ell\) on \(W\), put \(D_t=\ell\circ(e\rho(\gamma(t))-\sigma(\gamma(t))e)\), a functional on \(V\). The previous step and \(eA=Be\) give \(\frac{d}{dt}D_t(v)=D_t(Av)\) for every \(v\), and \(D_0=0\).
- Uniqueness. Fix a basis \(b_1,\dots,b_N\) of \(V\) and let \(A_0\) be the matrix of \(A\). The row vector \(r(t)=(D_t(b_j))_j\) satisfies \(r'(t)=r(t)A_0\) with \(r(0)=0\). The uniqueness theorem `ComplexSphericalLieGroup.eq_zero_of_hasDerivAt_vecMul` of the module `ComplexSphericalLieGroup` gives \(r=0\), hence \(D_t=0\) for every \(\ell\) and \(t\). A vector of \(W\) killed by every functional is zero (`Module.forall_dual_apply_eq_zero_iff`).

## Source

This is the familiar fact that, for a connected Lie group, a linear map intertwining the differentiated representations of the Lie algebra intertwines the group representations, here proved along a single one-parameter subgroup. The finite-dimensional coefficient systems of Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de \(\mathrm{GL}(n)\)*, Publications mathématiques de l'IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`, §3.2 (printed pp. 109–110) and §3.3 (printed pp. 117–118), are given simultaneously as representations of a real group and of its complexified Lie algebra. The relative cohomology \(H^\bullet(\mathfrak g,K;\cdot)\) uses both. The module `HarrisUnitaryCompactIntertwiner` applies this theorem to curves in the compact group \(K\).
