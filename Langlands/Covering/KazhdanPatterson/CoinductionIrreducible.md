# Mackey's irreducibility criterion for a normal subgroup of finite index

This module proves the sufficiency half of Mackey's irreducibility
criterion for coinduction from a normal subgroup \(H\) of finite index
in a group \(G\). The criterion holds for complex representations of
arbitrary dimension: if \(\theta\) is irreducible and no conjugate of
\(\theta\) by an element outside \(H\) has a nonzero intertwining map to
\(\theta\), then the coinduced representation is irreducible. This is
the statement Mezo uses in Step 4 of his metaplectic tensor product,
where the representations are in general infinite-dimensional.

The Library's module `Langlands.Representation.Clifford.Coinduction`
proves the same conclusion, `Clifford.coind_isIrreducible`, for a
finite-dimensional \(\theta\), through scalar endomorphisms and
semisimplicity of the coinduction. This module drops finite dimension
and uses neither Schur's lemma nor semisimplicity. It works in the same
model and reuses that module's `extendByZero`, `coind_extendByZero`,
`extendByZero_injective`, `sum_coind_extendByZero` and the hypothesis
`ConjugatesDisjoint`.

## Setting

\(G\) is a group, \(H\) a normal subgroup, \(V\) a complex vector space
and \(\theta\) a representation of \(H\) on \(V\). The coinduction
`θ.coind H.subtype` acts by right translation on the space
`coindV H.subtype θ` of functions \(f\colon G\to V\) with
\(f(hy)=\theta(h)f(y)\).

- `coind_eq_zero_iff_of_mk_eq`: whether such a function vanishes at
  \(y\) depends only on the coset of \(y\) in \(G/H\). If \(yH=zH\), then
  \(z=(zy^{-1})y\) with \(zy^{-1}\in H\) by normality, and
  \(f(z)=\theta(zy^{-1})f(y)\), where \(\theta(zy^{-1})\) is injective.
- `coindSupport f` is the set of cosets in \(G/H\) on which \(f\) does
  not vanish (`mk_mem_coindSupport_iff`).
- `ncard_coindSupport_coind_le`: for finite index, translating \(f\) by
  an element \(x\) does not increase the number of cosets in the
  support. The support of the translate is contained in the image of
  the support of \(f\) under right multiplication by the coset of
  \(x^{-1}\).

## The criterion

`isIrreducible_coind_of_conjugatesDisjoint`: let \(H\) have finite
index and \(V\) be nonzero. If \(\theta\) is irreducible and
`ConjugatesDisjoint H H le_rfl θ θ` holds, then the coinduction of
\(\theta\) is irreducible. The hypothesis says that for every
\(x\notin H\), every linear map \(T\) with
\(T\theta(xnx^{-1})=\theta(n)T\) for all \(n\in H\) is zero.

The proof is a minimal-support argument. The coinduction is nonzero,
since `extendByZero` is injective. Let \(U\) be a nonzero
subrepresentation. Choose a nonzero \(f_1\in U\) whose support has the
fewest cosets, and translate it by an element \(x\) with
\(f_1(x)\neq0\). The translate \(f\) lies in \(U\), satisfies
\(f(1)\neq0\), and its support has no more cosets than that of
\(f_1\), so it is again minimal.

1. Let \(Z\) be the subspace of those \(g\in U\) that vanish wherever
   \(f\) does. An element of \(Z\) vanishing at \(1\) has a strictly
   smaller support, hence is zero. So evaluation at \(1\) is injective
   on \(Z\).
2. Right translation by elements of \(H\) preserves \(Z\), by normality
   of \(H\), and evaluation at \(1\) intertwines it with \(\theta\). So
   the image of \(Z\) is a nonzero subrepresentation of \(\theta\),
   hence all of \(V\). Evaluation at \(1\) is then a linear isomorphism
   \(Z\cong V\).
3. If \(f(q)\neq0\) for some \(q\notin H\), then the map
   \(g(1)\mapsto g(q)\), for \(g\in Z\), is a nonzero linear map \(T\) on
   \(V\) with \(T\theta(q^{-1}nq)=\theta(n)T\) for \(n\in H\). This
   contradicts the hypothesis for \(x=q^{-1}\). So \(f\) vanishes
   outside \(H\), and \(f\) is the extension by zero of \(f(1)\).
4. The vectors \(v\) whose extension by zero lies in \(U\) form a
   subrepresentation of \(\theta\) (`coind_extendByZero`) containing
   \(f(1)\neq0\), hence all of \(V\). Every element of the coinduction
   is a sum of translates of extensions by zero
   (`sum_coind_extendByZero`), so \(U\) is everything.

## Sources

J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts
in Mathematics 42, Springer, 1977,
[doi:10.1007/978-1-4684-9458-7](https://doi.org/10.1007/978-1-4684-9458-7),
§7.4, Proposition 23, printed p. 59 (PDF p. 67), and its Corollary for a
normal subgroup, printed p. 60 (PDF p. 68). For finite groups and \(H\)
normal, the Corollary states that the induced representation of
\(\rho\) is irreducible if and only if \(\rho\) is irreducible and not
isomorphic to any of its conjugates by elements outside \(H\). Serre's
proof computes \(\langle V,V\rangle_G\) with Frobenius reciprocity and
characters. The module proves only the sufficiency, for arbitrary
groups of finite index and arbitrary dimension, by the minimal-support
argument above. That argument is derived and does not follow Serre.
Its hypothesis is the absence of nonzero intertwining maps rather than
non-isomorphism. The two agree for irreducible representations, since a
nonzero intertwining map between irreducible complex representations is
an equivalence (the Library's
`FiniteRepresentation.SplitDegree.nonempty_equiv_of_ne_zero`). The
module does not formalize that comparison.

Mezo, *Metaplectic tensor products for irreducible representations*,
Pacific J. Math. 215 (2004), 85–96,
[doi:10.2140/pjm.2004.215.85](https://doi.org/10.2140/pjm.2004.215.85),
§4, Step 4, printed p. 92 (PDF p. 9): Mackey's criterion ensures that
the representation of the covered Levi subgroup induced from the
extension \(\rho''\) of Step 3 is irreducible. Mezo's induction is
smooth induction. The module works with the algebraic coinduction and
does not compare it with smooth induction. It does not apply the
criterion to the covered Levi subgroup.
