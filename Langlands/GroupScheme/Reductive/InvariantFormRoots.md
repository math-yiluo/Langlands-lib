# Invariant forms on the Lie algebra of a split reductive group

Let \(G\) be a connected reductive group over a field \(k\) of characteristic zero,
\(i : T\to G\) a split maximal torus and \(P\) a root datum of \((G,T)\)
(`IsRootDatumOf i P`). Write \(\mathfrak g\) for `Additive (lieKernel G k)`,
\(\mathfrak g_a\) for the weight space `weightSpace i a` of a character \(a\) of \(T\), and
\(\mathfrak t=\mathfrak g_0\). For a cocharacter \(\nu\), `corootVector i ν` is the tangent
vector \(H_\nu\) of \(i\circ\nu\); write \(H_r\) for that of the coroot \(\alpha_r^\vee\).

Let \(D\) be a bilinear form on \(\mathfrak g\) invariant under the bracket:
\(D([z,x],y)+D(x,[z,y])=0\). Over the complex numbers, the facts below are the classical
statements that a symmetric invariant form on a reductive Lie algebra is determined by its
restriction to a Cartan subalgebra, and is nondegenerate if that restriction is. Here they are
proved for
the Lie algebra of the group scheme from the root datum, by the weight-decomposition lemmas of
`Langlands.Algebra.WeightInvariantForm`.

## Weights

- `corootVector_mem`: \(H_\nu\in\mathfrak t\); it is the image of a tangent vector of \(T\)
  (`targetMap_mem_weightSpace_zero`).
- `apply_lie_corootVector`: for \(e\in\mathfrak g_a\) and any \(f\),
  \(D([e,f],H_\nu)=\langle a,\nu\rangle\,D(f,e)\). It follows from invariance and
  \([H_\nu,e]=\langle a,\nu\rangle e\) (`lie_cocharacterLieVector_of_mem_torusWeight`).
- `orth`: \(D(\mathfrak g_a,\mathfrak g_b)=0\) when \(a+b\neq0\). Choose a cocharacter
  \(\nu\) with \(\langle a+b,\nu\rangle\neq0\) (`IsSplitTorus.exists_regular_on_finite`);
  invariance gives \(\langle a+b,\nu\rangle D(x,y)=0\), and \(k\) has characteristic zero.
- `eq_zero_or_mem_range`: a nonzero weight space with nonzero weight is a root space of \(P\).
- `corootVector_coroot_ne_zero`: \(H_r\neq0\), since \(H_r\) acts on the nonzero root line
  \(\mathfrak g_{\alpha_r}\) (`finrank_weightSpace_root`) by
  \(\langle\alpha_r,\alpha_r^\vee\rangle=2\).

## Determination by the toral part

Both results apply `WeightInvariantForm` to the weight decomposition
`isInternal_weightSpace_of_isSplitTorus`, with orthogonality `orth`, the roots as the set
\(R\), and root lines (`finrank_weightSpace_root`). For each root \(\alpha_r\),
`SplitKillingForm.exists_rootPair` gives \(e\in\mathfrak g_{\alpha_r}\),
\(f\in\mathfrak g_{-\alpha_r}\) with \([e,f]=H_r\).

- `eq_zero_of_toral`: if \(D\) is symmetric and vanishes on \(\mathfrak t\times\mathfrak t\),
  then \(D=0\). For \(f'\in\mathfrak g_{-\alpha_r}\), the vector \([e,f']\) lies in
  \(\mathfrak t\) (`lie_mem_weightSpace_add`), so
  \(0=D([e,f'],H_r)=2\,D(f',e)\) by `apply_lie_corootVector`; and \(e\neq0\) because
  \([e,f]=H_r\neq0\).
- `nondegenerate_of_toral`: if \(D\) is symmetric and separating on \(\mathfrak t\) (every
  \(x\in\mathfrak t\) with \(D(x,\mathfrak t)=0\) is zero), then \(D\) is nondegenerate. It
  suffices that \(D\) pairs each root line \(\mathfrak g_{\alpha_r}\) nontrivially with
  \(\mathfrak g_{-\alpha_r}\). Otherwise, for \(y\in\mathfrak t\),
  \(D(H_r,y)=D([e,f],y)=D(f,[y,e])=0\) since \([y,e]\in\mathfrak g_{\alpha_r}\); so \(H_r\)
  lies in the radical of \(D\) on \(\mathfrak t\), hence \(H_r=0\), a contradiction.
- `nondegenerate_of_corootVector`: the same conclusion if every \(x\in\mathfrak t\) with
  \(D(x,H_\nu)=0\) for all cocharacters \(\nu\) is zero.
