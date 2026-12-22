# The Killing form of a split connected reductive group

Let \(G\) be a connected reductive group over a field \(k\) of any characteristic,
\(i : T \to G\) a split maximal torus and \(P\) a root datum of \((G,T)\)
(`IsRootDatumOf i P`), indexed by a finite type \(J\). Write \(\mathfrak g\) for the Lie
algebra `lieKernel G k` and \(\mathfrak g_a\) for the weight space of the character \(a\) of
\(T\). For a cocharacter \(\nu\) of \(T\), `corootVector i ν` is the tangent vector
\(d\nu(1)\in\mathfrak g\) of \(i\circ\nu\); write \(H_r\) for the tangent vector of the coroot
\(\alpha_r^\vee\).

The module shows that the Killing form \(\kappa\) of \(\mathfrak g\) controls the central
quotient as soon as no coroot square length vanishes in \(k\). Over the complex numbers these
are classical facts about semisimple Lie algebras; here they are proved for the Lie algebra of
the group scheme, in every characteristic, from the root datum of \((G,T)\).

## Root vectors and coroot vectors

- `finrank_weightSpace_root`: every root space \(\mathfrak g_{\alpha_j}\) is a line; this is
  read off the line `splitRootLieLine` attached to a root.
- `exists_rootPair`: for every root \(\alpha_r\) there are \(e\in\mathfrak g_{\alpha_r}\) and
  \(f\in\mathfrak g_{-\alpha_r}\) with \([e,f]=H_r\). The pair is the tangent pair of the
  rank-one relations `hasRootRankOneRelations_of_rootDatum`.
- `latticePairing_root_coroot`: the pairing of the torus lattices restricts on roots and
  coroots to the pairing of \(P\).

## The Killing form on coroot vectors

- `killingForm_corootVector_self`:
  \(\kappa(H_r,H_r) = (\alpha_r^\vee,\alpha_r^\vee)\), the value of the coroot form
  `P.CorootForm` cast to \(k\). The torus acts on \(\mathfrak g_a\) through \(a\), so \(H_r\)
  acts on \(\mathfrak g_a\) by the scalar \(\langle a,\alpha_r^\vee\rangle\). The weight
  decomposition `isInternal_weightSpace_of_isSplitTorus` and the trace formula
  `WeightKilling.killingForm_self_eq_sum` give
  \(\kappa(H_r,H_r)=\sum_a \langle a,\alpha_r^\vee\rangle^2\dim\mathfrak g_a\), where \(a\)
  runs over \(0\) and the roots. The zero weight contributes nothing and each root space is a
  line, so the sum is \(\sum_j\langle\alpha_j,\alpha_r^\vee\rangle^2\), which is the coroot
  form `CorootLengthPrime.corootForm_coroot_self`.
- `killingForm_corootVector_eq_two_mul`: if \(f\in\mathfrak g_{-\alpha_r}\) and
  \([e,f]=H_r\) then \(\kappa(H_r,H_r)=2\kappa(e,f)\), by invariance
  \(\kappa([e,f],H_r)=\kappa(e,[f,H_r])\) and \([H_r,f]=-2f\).

## The zero weight space

`lie_eq_zero_of_mem_weightSpace_zero`: the zero weight space is abelian. It is contained in
the tangent space of the torus (`AbsoluteBorelOvergroup.weightSpace_zero_le_tangentSubmodule`),
so every \(x\in\mathfrak g_0\) is the image of a tangent vector \(\xi\) of \(T\), and an element
\(y\in\mathfrak g_0\) is a zero weight vector for the adjoint action
(`mem_adjointWeightSpace_of_mem_torusWeightSpace`), on which the image of \(\xi\) acts through the
differential of the trivial character, which is zero.

## Consequences

- `isKilling_centerQuotient`: if \((\alpha_r^\vee,\alpha_r^\vee)\neq0\) in \(k\) for every
  \(r\), the Killing form of \(\mathfrak g/\mathfrak z(\mathfrak g)\) is nondegenerate. By
  `WeightKilling.isKilling_centerQuotient_of_killingForm` it suffices that every \(x\) with
  \(\kappa(x,\cdot)=0\) is central, which `WeightKilling.mem_center_of_killingForm_eq_zero`
  gives from: the weight decomposition, the bracket rule
  \([\mathfrak g_a,\mathfrak g_b]\subseteq\mathfrak g_{a+b}\), the abelian zero weight space,
  the root spaces being lines, and, for every root, a pair \(e,f\) as above with
  \(\kappa(e,f)\neq0\); the last holds because \(2\kappa(e,f)=\kappa(H_r,H_r)\neq0\).
- `mem_derivedSeries_of_mem_weightSpace_root`: if
  \((\alpha_r^\vee,\alpha_r^\vee)\neq0\) in \(k\) then \(2\neq0\) in \(k\) (by the two formulas
  for \(\kappa(H_r,H_r)\)), and every \(x\in\mathfrak g_{\alpha_r}\) is the bracket
  \(x=[\tfrac12H_r,x]\), so it lies in \([\mathfrak g,\mathfrak g]\).
- `mem_range_ad_sq`: if no coroot square length vanishes in \(k\), an element \(e\) of the
  sum of the root spaces with \((\operatorname{ad}e)^n=0\) for some \(n<\operatorname{char}k\)
  lies in the range of \((\operatorname{ad}e)^2\). Such an \(e\) lies in the derived algebra by
  the previous item, and `WeightKilling.mem_range_ad_sq_of_mem_derived` applies, using the
  nondegenerate Killing form of the central quotient.
