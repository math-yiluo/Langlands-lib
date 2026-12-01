# Steinberg symbols on principal units

Notation is that of `Langlands.KTheory.MooreSymbol.UnitLevels`: \(F\) is a
nonarchimedean local field with normalized valuation \(\nu\), \(U_j\) is
`unitLevel F j`, `grade F π j x` is the residue of \((x-1)/\pi^j\) on \(U_j\),
and \(q\) is the order of the residue field \(k\). A Steinberg symbol
`SteinbergSymbol K A` is a function \(K^\times\times K^\times\to A\) to a
commutative group that is multiplicative in each variable and satisfies
\(s(a,1-a)=1\) for \(a\ne 0,1\).

## Laws of Steinberg symbols

For any field \(K\):

- `leftHom s b` and `rightHom s a` are the two partial maps as monoid
  homomorphisms; `symbol_one_left`, `symbol_inv_left`, `symbol_div_left`,
  `symbol_pow_left`, `symbol_zpow_left` and their right-hand versions follow.
- The laws \(s(a,-a)=1\) and \(s(a,b)\,s(b,a)=1\) are
  `SteinbergSymbol.neg_self`, `SteinbergSymbol.mul_swap` and
  `SteinbergSymbol.swap` of the module `Langlands.KTheory.MilnorK2Laws`.
  `symbol_self`: \(s(a,a)=s(a,-1)^{-1}\).
- `symbolPow s P` (the values \(s(a,b)^P\)), `symbolMap s f` (the values
  \(f(s(a,b))\) for a homomorphism \(f\)) and `symbolProd s t` (the pairs
  \((s(a,b),t(a,b))\) in \(A\times B\)) are again Steinberg symbols.

## Uniformizers generate

`mem_of_forall_isUniformizer`: a subgroup of \(F^\times\) that contains every
uniformizer is all of \(F^\times\). If \(\nu(a)=\exp(k)\) and \(\pi_0\) is
`localUniformizer F`, then \(u=a\pi_0^{k}\) has valuation one, \(\pi_0u\) is a
uniformizer and \(a=\pi_0^{-k-1}(\pi_0u)\).

## Approximation

The following is J. Milnor, *Introduction to Algebraic K-Theory* (1971),
Appendix, Lemma A.9 and Main Lemma A.6, printed pp. 169–172, for an arbitrary
Steinberg symbol \(T\) on \(F\) in place of Milnor's universal symbol. For a
unit \(\pi\) and \(P\in\mathbb N\), `approxKernel T π P` is the subgroup of
\(y\in F^\times\) with \(T(\pi,y)^P=1\) (`mem_approxKernel`); it grows with
\(P\) under divisibility (`approxKernel_mono`).

- `symbol_teichmuller_unitLevel_one`: if \(\eta^{q-1}=1\) then
  \(T(\eta,y)=1\) for \(y\in U_1\), because \(y\) is a \((q-1)\)-th power.
- `symbol_oneAddUnit_pow_eq_one` (Lemma A.9): for a uniformizer \(\pi\),
  \(n\ge1\) and \(\eta^{q-1}=1\),
  \(T(\pi,(1-\pi^n\eta)^n)=1\). Indeed
  \(T(\pi^n,y)=T(\pi^n\eta,y)\,T(\eta,y)^{-1}\) with \(y=1-\pi^n\eta\); the
  first factor is a Steinberg relation and the second is trivial by the
  previous item.
- `unitLevel_le_approxKernel_sup_of_mul`: let \(i=d\,i_1\) with \(i\ge1\) and
  \(i_1\ne0\) in \(k\). Every \(x\in U_i\) is congruent modulo \(U_{i+1}\) to
  some \(y\) with \(T(\pi,y)^d=1\). If \(\mathrm{grade}(x)=0\), then
  \(x\in U_{i+1}\) and \(y=1\) (`grade_eq_zero_iff`). Otherwise take
  \(y=(1-\pi^i\eta)^{i_1}\) for the Teichmüller lift \(\eta\) of the nonzero
  residue \(-\,\mathrm{grade}(x)/i_1\): then \(y\) has the same grade as
  \(x\), and \(T(\pi,y)^d=T(\pi,(1-\pi^i\eta)^i)=1\) by Lemma A.9. These are
  the two representatives of Case 1 in Milnor's proof of Lemma A.6, printed
  p. 171.
- `unitLevel_le_approxKernel_sup_of_natCast_eq_zero` (\(p=0\) in \(F\)): for
  every \(i\ge1\), \(U_i\le \mathrm{approxKernel}(T,\pi,1)\sqcup U_{i+1}\).
  By strong induction on \(i\). If \(p\nmid i\) use the previous item with
  \(d=1\). If \(i=pj\), the Frobenius of the finite residue field is
  surjective, so \(x\) has the grade of \(w^p\) for some \(w\in U_j\)
  (`pow_prime_grade_of_natCast_eq_zero`); by induction \(w=s\,w'\) with
  \(T(\pi,s)=1\) and \(w'\in U_{j+1}\), and \(x\equiv s^p\) modulo
  \(U_{i+1}\).
- `unitLevel_le_approxKernel_sup_of_natCast_ne_zero` (\(\nu(p)=\exp(-e)\),
  \(e\ge1\), and \(pe<p^K\)): for every \(i\ge1\),
  \(U_i\le \mathrm{approxKernel}(T,\pi,p^K)\sqcup U_{i+1}\). By strong
  induction on \(i\). If \(pe<(p-1)i\), put \(j=i-e\); then \(e<(p-1)j\), so
  \(x=w^p\) with \(w\in U_j\) (`unitLevel_add_le_powLevel`), by induction
  \(w=s\,w'\) as before, and \(w'^p\in U_{i+1}\). Otherwise write
  \(i=p^v i_1\) with \(p\nmid i_1\); then \(p^v\le i\le(p-1)i\le pe<p^K\), so
  \(v<K\) and the direct representatives of the third item work with
  \(d=p^v\mid p^K\).
- `residueChar F` is the characteristic \(p\) of \(k\), a prime with
  \(p=0\) in \(k\); `exists_valuation_residueChar` gives \(e\ge1\) with
  \(\nu(p)=\exp(-e)\) when \(p\ne0\) in \(F\).
- `exists_approxExponent`: there is \(K\) such that for every coefficient group
  \(A\) (in a fixed universe), every Steinberg symbol \(T\), every
  uniformizer \(\pi\) and every \(M\),
  \(U_1\le\mathrm{approxKernel}(T,\pi,p^K)\sqcup U_M\). One may take \(K=0\)
  when \(p=0\) in \(F\) and \(K=e+1\) otherwise; the levels are joined by
  `unitLevel_le_sup_of_step`.

Milnor's exponent is the \(p\)-power \(p^s\) defined before Lemma A.6
(\(p^s=1\) if \(F\) has no nontrivial \(p\)-th root of unity, otherwise the
highest power of \(p\) dividing \(pe/(p-1)\)), and his Case 4 treats the
level \(pe/(p-1)\) through the cokernel of the \(p\)-th power map. The
exponent \(p^K\) used here may be larger, and every level that is not
reached by a \(p\)-th power lift is treated by the direct representatives of
Lemma A.9, so no cokernel argument is needed.

## Closing the approximation

- `unitLevel_one_le_of_isClosed`: if \(S\) is a closed subgroup of
  \(F^\times\) and \(U_1\le S\sqcup U_M\) for every \(M\), then \(U_1\le S\),
  since the levels form a neighbourhood basis of \(1\)
  (`exists_unitLevel_subset_of_mem_nhds`).
- `unitLevel_one_le_of_unitLevel_le`: the same conclusion if one
  \(U_M\le S\).
- `symbol_pow_eq_one_of_forall_isUniformizer`: if
  \(U_1\le\mathrm{approxKernel}(T,\pi,P)\) for every uniformizer \(\pi\), then
  \(T(a,u)^P=1\) for all \(a\in F^\times\) and \(u\in U_1\), because the
  \(a\) with \(T(a,u)^P=1\) form a subgroup containing every uniformizer.
- `symbol_pow_eq_one_of_continuous` (Milnor's Corollary A.7, p. 169): if
  \(T\) is jointly continuous with values in a \(T_1\) topological group with
  continuous multiplication, the approximation gives \(T(a,u)^P=1\) for
  \(u\in U_1\). The approximation kernel is closed as the preimage of a point.
  Milnor assumes weak continuity and passes to the limit of a sequence.
- `symbol_pow_eq_one_of_exponent`: the same conclusion if the values of
  \(T\) have exponent \(N\) with \(N\ne0\) in \(F\); here a deep level
  consists of \(N\)-th powers (`exists_unitLevel_subset_pow`) and so lies in
  the approximation kernel.
