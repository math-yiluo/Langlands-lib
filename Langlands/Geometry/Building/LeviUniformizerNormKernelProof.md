# The Levi uniformizer quotient and a strict norm-kernel point

`Langlands.GroupScheme.CocharacterUniformizer.leviUniformizerNormKernel`
proves `LeviUniformizerNormKernelStatement`, the proposition in Renard
V.3.25 for the specified rational Levi of a proper rational parabolic. The
notation \(C,D,N,H,Q,K,m\) is that of the statement's Markdown page.
Composites of morphisms are written `≫`, the first map on the left, as in
Lean; \(\circ\) is reserved for maps of point groups.

## The factor of the ambient split component

`parabolicRootPresentationExistence` supplies a compatible root presentation
`r` of \(p,l,a\). Its lemma `exists_levi_factor_of_isCentral`, applied to the
central map \(b\), gives \(j:B\to M\) with `j ≫ l ≫ p = b` as morphisms
\(B\to G\). The composite `l ≫ p` is a closed subgroup, so `IsCentral.of_comp`
shows that \(j\) is central in \(M\). The split-component property of \(a\)
(`IsSplitComponent.exists_factor`) then factors \(j\) through \(a\), giving
\(f:B\to A\) with `f ≫ a ≫ l ≫ p = b`. Consequently
\(m(i(y))=b(y)\) for every \(y\in B(F)\), where \(i\) is the map of
\(f\) on \(F\)-points.

## Injectivity and proper image

Because \(b\) is a monomorphism, the identity \(m\circ i=b\) on \(F\)-points
shows that \(i\) is injective.

For proper image, \(p\) is not an isomorphism because its all-test range is not
the whole group functor (`SubgroupFunctor.range_eq_top_of_isIso`). The lemma
`restrictedRoots_nonempty_of_not_isIso` then supplies a simple relative root
\(\alpha\) of the presentation outside its Levi set \(J\). Two order
computations, used again below, are made for any compatible presentation
\(s\):

- At the uniformizer point \(t\) of \(A(F)\) given by the presentation's
  split-component cocharacter, every restricted complementary simple
  character `s.f ≫ α` has positive order. This is the standardness of
  that cocharacter (`isStandard_splitComponentCocharacter`), read through
  `rationalCharacterValuation_latticeSection` and the restricted pairing.
- On \(i(B(F))\) every restricted simple character has order zero. The
  composite of \(f\), \(s.f:A\to T\) and the maximal split torus
  \(s.i:T\to G\) of the presentation is the central map \(b\) (by the
  compatibility identity `s.f ≫ s.i = a ≫ l ≫ p`), so
  `root_restrict_eq_zero_of_isCentral` makes the restriction of a relative
  root to \(B\) trivial.

If \(i\) were surjective, \(t\) would be \(i(y)\) for some \(y\), and its order
at `r.f ≫ α` would be both positive and zero.

## The subgroup identities

Uniformizer evaluation commutes with \(f\) (`map_latticeSection`), so the
image under \(i\) of a uniformizer point of \(B(F)\) is a uniformizer point
of \(A(F)\). This gives \(D\subseteq C\).

For \(D\cap N=\{1\}\), take a cocharacter \(c\) of \(B\) whose uniformizer
point \(u_c\in B(F)\) satisfies \(m(i(u_c))\in{}^0G\). Then
\(b(u_c)\in{}^0G\), and `RenardCartan.splitComponentKernel` (Renard V.2.6)
shows that \(u_c\) lies in the norm kernel \({}^0B\) of \(B\). The zero
cocharacter has uniformizer point \(1\), also in \({}^0B\). The uniqueness
clause of `isUniformizerLatticeSection`, applied to the point \(1\), says that
exactly one cocharacter \(c'\) satisfies \(u_{c'}^{-1}\in{}^0B\). Hence
\(c=0\) and \(u_c=1\).

Let \(v\) be the valuation map of \(G(F)\) on the rational characters of
\(G\); its kernel is \({}^0G\) (`rationalCharacterValuation_ker`). Every point
of \(B(F)\) has the same ambient valuation as a uniformizer point
(`RenardCartan.exists_rationalCharacterValuation_map_eq`), and
\(m\circ i=b\) on points. Hence \(v(m(D))=v(H)\). Since \(v^{-1}(v(H))=Q\),
pulling this common image back along \(v\circ m\) gives
\(m^{-1}(Q)=D\,N\), because the kernel of \(v\circ m\) is \(N\).
Intersecting with \(C\) and using \(D\subseteq C\) (the modular law) gives
\(C\cap m^{-1}(Q)=D\,(C\cap N)=K\).

## The quotient injection and finiteness

The composite of the inclusion of \(C\), the map \(m\) and the quotient map
\(G(F)\to G(F)/Q\) has kernel \(K\) viewed in \(C\), by the identity just
proved. Its kernel lift is the required injective homomorphism
\(q:C/K\to G(F)/Q\), and \(q\) sends the class of \(x\) to the class of
\(m(x)\) by definition.

The quotient \(G(F)/Q\) is finite by `finite_rationalCentralQuotient`. Its
finite-index premise on the ambient split valuation image is
`RenardCartan.finiteIndex_splitValuationImage_of_injective`, whose injectivity
premise on character restriction along \(b\) is the first clause of
`characterRestriction`. Since \(q\) is injective, \(C/K\) is finite.

## A strict point in the norm kernel

Fix a compatible presentation \(s\) and the uniformizer point \(t\in C\)
described above. Let \(n\) be the index of \(K\) in \(C\), which is positive
because the quotient is finite. Then \(t^n\in K=D\,(C\cap N)\), so
\(t^n=d\,x\) with \(d\in D\) and \(x\in C\cap N\). For a restricted
complementary simple character \(\chi\) = `s.f ≫ α`, the order of \(\chi\)
at \(t^n\) is \(n\) times its order at \(t\), hence positive. Its order at
\(d\) is zero, so its order at \(x\) equals its order at \(t^n\) and is
positive. By `characterNorm_lt_one_iff`, \(|\chi(x)|_F<1\) for each such
\(\chi\). Hence \(x\) lies in the strict cone `CAstrict` for this
presentation, and \(x\in N\).

David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, V.3.25, printed p. 117 (PDF p. 123).
