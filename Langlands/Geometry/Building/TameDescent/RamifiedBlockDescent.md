# Galois descent of the factors of a root block

## Setting

Let \(K/k\) be a finite Galois extension with group \(\Gamma\), \(G\) an affine
group over \(k\) and \(G_K\) its base change (`baseChanged k K G`). Write
\(g\mapsto g_K\) for scalar extension of rational points
(`rationalExtend k K G`) and \(\sigma\cdot z\) for coefficient conjugation of
\(z\in G_K(K)\) by \(\sigma\in\Gamma\) (`rationalConjugate k K G σ`). For
building data on an apartment, \(U_{a,x,r}\) is the filtration subgroup of a
relative root \(a\) at the point \(x\) (`KPApartmentData.filtration`),
\(U_{2a,x,r}\) is the doubled-root filtration (`doubleFiltration`, the trivial
group when \(2a\) is not a root), and the root block is the set product
\(U_{a,x,r}U_{2a,x,r}\) (`filtrationBlock x (fun _ => r) a`).

## Declarations

*Fixed factors of rational points* (namespace
`Langlands.GroupScheme.GaloisPointComparison`).

- `exists_rationalExtend_factors_of_divisible`: let \(U,V\le G_K(K)\) be
  stable under coefficient conjugation, with \(U\cap V\) commutative, every
  element of \(U\cap V\) an \([K:k]\)-th power of an element of \(U\cap V\),
  and no nontrivial \([K:k]\)-torsion in \(U\cap V\). If \(g\in G(k)\) and
  \(g_K=uv\) with \(u\in U\), \(v\in V\), then \(g=u_0v_0\) with
  \(u_0,v_0\in G(k)\), \((u_0)_K\in U\) and \((v_0)_K\in V\).

*Root groups* (namespace `Langlands.Geometry.Building`). Let \(S\) be a split
torus, \(i\colon S\to G\) a homomorphism with \(G\) smooth over a field \(k\),
and \(a\neq0\) a character of \(S\) none of whose multiples \(na\), \(n\ge2\),
is a relative root.

- `rootGroupPoints_mul_comm`: any two points of the root group \(U_a(k)\)
  (`rootGroupPoints i a`) commute.
- `rootGroupPoints_eq_one_of_pow_eq_one`: if \(n\neq0\) in \(k\), a point
  \(g\in U_a(k)\) with \(g^n=1\) is trivial.

*Filtrations of doubled roots* (namespace
`Langlands.Geometry.Building.KPApartmentData`).

- `mem_filtration_iff_mem_filtration_two_nsmul`: if \(a\) and \(2a\) are
  relative roots and \(g\in U_{2a}(k)\), then \(g\in U_{a,x,r}\) if and only if
  \(g\in U_{2a,x,2r}\) (axiom V 4 in terms of filtrations), for every real
  \(r\).

*Integer-valued building data* (namespace
`Langlands.Geometry.Building.IntegerValuationBuildingData`). Let \(v\) be a
valuation of a field with values in \(\mathbb Z\cup\{0\}\) (written
multiplicatively).

- `exists_pow_eq_of_mem_filtration`: let \(B\) be building data for a
  quasi-split group \(G\) over \((k,v)\), with \(v\) surjective and its
  valuation ring Henselian, and let \(b\) be a relative root without higher
  multiples. If \(n\) is a unit of the valuation ring, every element of
  \(U_{b,x,s}\) is the \(n\)-th power of an element of \(U_{b,x,s}\).
- `exists_rationalExtend_filtrationBlock_factors`: let \(C\) be building data
  for \(G_K\) over \((K,v)\), with \(v\) surjective, its valuation ring
  Henselian, \([K:k]\) a unit of the valuation ring, and \(G_K\) quasi-split.
  Let \(x\) be a point of the apartment of \(C\), \(a\) a relative root and
  \(r\ge0\), and suppose that coefficient conjugation by every
  \(\sigma\in\Gamma\) maps \(U_{a,x,r}\) and \(U_{2a,x,r}\) into themselves.
  If \(g\in G(k)\) and \(g_K\in U_{a,x,r}U_{2a,x,r}\), then \(g=u_0v_0\) with
  \(u_0,v_0\in G(k)\), \((u_0)_K\in U_{a,x,r}\) and \((v_0)_K\in U_{2a,x,r}\).

*Closed statement* (namespace `Langlands.Geometry.Building`).

- `RootBlockFactorDescentStatement` is the closed form of
  `exists_rationalExtend_filtrationBlock_factors`, quantified over the fields,
  the group, the valuation, the building data, the point, the root, the depth
  and the point \(g\); `rootBlockFactorDescent` proves it.

## Proofs

*Fixed factors.* Coefficient conjugation is an action of \(\Gamma\) on
\(G_K(K)\) by automorphisms (`rationalConjugate_mul`), and \(g_K\) is fixed
(`rationalConjugate_rationalExtend`). Since \(|\Gamma|=[K:k]\)
(`IsGalois.card_aut_eq_finrank`), `Langlands.GroupTheory.exists_fixed_factors_of_divisible`
gives fixed \(u_1\in U\), \(v_1\in V\) with \(u_1v_1=uv\). Fixed points are
extensions of rational points (`exists_rationalExtend_eq_of_fixed`), and
scalar extension of rational points of an affine group is injective
(`rationalExtend_injective_of_isAffine`), which gives \(u_0v_0=g\).

*Root groups.* The Library's comparison `rootPointLieEquiv` is an additive
isomorphism from \(U_a(k)\) (written additively) onto the weight space of
\(a\), a \(k\)-vector space. Commutativity transfers through it, and
\(g^n=1\) becomes \(n\cdot X=0\) for the image \(X\) of \(g\), whence \(X=0\).

*Doubled roots.* For \(g\in U_{2a}(k)\) the valuation of \(g\) at \(2a\) is
twice its valuation at \(a\) (axiom V 4, `isValuation.double`), and
\(U_{2a}(k)\le U_a(k)\) (`RelativeRoot.double_subgroup_le`).

*Divisibility.* By `quasiSplit_exists_rootPointLieEquiv_filtration_iff`
there are a finite separable extension \(E/k\), a \(k\)-linear isomorphism
\(\Lambda\) of \(E\) onto the weight space of \(b\) and a real \(c\) such that
\(g\in U_b(k)\) lies in \(U_{b,x,s}\) exactly when \(\Lambda^{-1}\) of its
image under `rootPointLieEquiv` has valuation at least \(s-c\). If \(d\) is an
inverse of \(n\) in the valuation ring, the point whose image is \(d\) times
the image of \(g\) lies in \(U_{b,x,s}\) (the depth lattices are modules over
the valuation ring) and its \(n\)-th power is \(g\).

*Root blocks.* Write \(g_K=uw\) with \(u\in U_{a,x,r}\) and
\(w\in U_{2a,x,r}\). If \(2a\) is not a root, \(w=1\) and \(g\) itself is the
first factor. If \(2a\) is a root, the doubled root \(2a\) has no higher
multiples, by the relative root system (`relativeRootSystem`,
`hasNoHigherRoots_two_nsmul`). For \(r\ge0\) the intersection
\(U_{a,x,r}\cap U_{2a,x,r}\) equals \(U_{2a,x,2r}\) by the V 4 lemma above and
the antitonicity of filtrations. This group lies in \(U_{2a}(K)\), so it is
commutative and without \([K:k]\)-torsion, and it is
\([K:k]\)-divisible by `exists_pow_eq_of_mem_filtration`. The fixed-factor
theorem then applies to \(U_{a,x,r}\) and \(U_{2a,x,r}\).

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023): Proposition
12.9.4 identifies concave filtration groups and their integral models with
fixed points under a tame Galois group, and Theorem 13.5.1 (§13.5) gives
the comparison of Moy–Prasad quotients with Lie algebra quotients when the
torus is weakly induced (alternative (1)), proved over the maximal
unramified extension and descended along it. The block convention and the
overlap computation follow Definition 7.3.3(1), Remark 7.3.4 and axiom V 4
of Definition 6.1.2. The factorwise descent of a root block here is not
stated in the book. It is derived from the root filtration axioms and the
vanishing of degree-one cohomology of a finite group with coefficients in a
commutative group uniquely divisible by the order of the acting group (Serre, *Local Fields*, Chapter VIII,
§1 and §2, Proposition 4 and Corollary 1, for Tate cohomology, which agrees
with ordinary cohomology in degree one; see
`Langlands.GroupTheory.DivisibleCocycleDescent`), applied to the
doubled-root filtration, whose divisibility comes from the Library's
coordinate description of root filtrations cited above.
