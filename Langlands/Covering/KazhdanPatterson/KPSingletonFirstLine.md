# The product \(Z([0,1]_{\rho\nu^x})\times\rho\nu^x\) on a cuspidal line is irreducible

Let \(\rho\) be an irreducible quasicuspidal genuine representation of rank \(d\) of the
Kazhdan–Patterson cover with reducibility exponent \(s_0\) (`IsKPReducibilityExponent`), and write
\(\rho\nu^x\) for `kpLineTwist x ρ`. With \(\nu_\rho=\nu^{s_0}\), the segment \([0,1]_{\rho\nu^x}\) is
\(\{\rho\nu^x,\rho\nu^{x+s_0}\}\), and the uniform Jacquet module of \(Z([0,1]_{\rho\nu^x})\) is the
metaplectic tensor product of the ascending word \((\rho\nu^x,\rho\nu^{x+s_0})\) (Kaplan, Lapid and
Zou, Proposition 7.2, p. 1082; the descending word belongs to \(L\)).

## Results

- `kpLineTwist_jacquet_tensor`: if the uniform Jacquet module of \(T\) is a metaplectic tensor
  product of \(\lambda\), then that of the real twist \(T\nu^t\) is a metaplectic tensor product of
  \(\lambda\nu^t\).
- `kpCuspidal_uniformSquare_isIrreducible`: every product of an irreducible quasicuspidal \(\pi\)
  with itself is irreducible (Kaplan, Lapid and Zou, Proposition 6.10, available in the Library).
- `hasReducibleTensorInduction_of_isKPReducibilityExponent`: a reducibility exponent \(s_0\) of
  \(\rho\) gives a metaplectic tensor product of \((\rho,\rho\nu^{s_0})\) with reducible normalized
  induction.
- `kpLine_first_isIrreducible`: let \(Z_1\) be irreducible of rank \(2d\) with uniform Jacquet module a
  metaplectic tensor product of the ascending word \((\rho\nu^x,\rho\nu^{x+s_0})\), as for
  \(Z_1=Z([0,1]_{\rho\nu^x})\), and \(Z_2\) irreducible of rank \(d\) with uniform Jacquet module
  \(\rho\nu^x\). Every product of \((Z_1,Z_2)\) is irreducible: this is the irreducibility of
  \(Z([0,1]_{\rho\nu^x})\times\rho\nu^x\) in Lapid and Mínguez, Lemma A.6, for the covers.

## Proof of `kpLine_first_isIrreducible`

Apply `kpSingletonFirst_isIrreducible` (module `KPSingletonFirstProduct`) to the letters
\((\rho\nu^x,\rho\nu^{x+s_0},\rho\nu^x)\), whose block scalars are \((b,c,b)\) with \(b\ne c\)
(`exists_kpLine_scalar_injective`). Its hypotheses hold:

- products of two copies of \(\rho\nu^x\) are irreducible by
  `kpCuspidal_uniformSquare_isIrreducible`;
- no irreducible subrepresentation has the single uniform Jacquet word
  \((\rho\nu^x,\rho\nu^{x+s_0},\rho\nu^x)\): choose \(s\) with \(\rho\nu^s\) unitarizable
  (`exists_unitarizable_kpLineTwist`), twist by \(\nu^{s-x}\) (`kpLineTwist_jacquet_tensor`), and apply
  `kpLine_false_of_middle_word` (module `KPSingletonMiddleWord`).

The statement is the case \(Z([0,1]_\rho)\times\rho\) of Lapid and Mínguez, Lemma A.6. Their proof
passes to the contragredient and uses the irreducibility of \(\rho\times L([0,1]_\rho)\); the proof
here is a different route, and both of its steps, the count of shuffles in
`kpSingletonFirst_isIrreducible` and the exclusion of the single word
\((\rho\nu^x,\rho\nu^{x+s_0},\rho\nu^x)\), are components of this formal proof rather than steps of
the source.

## Sources

- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A. Lemma A.6 (pp. 48–49 of the preprint).
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), Proposition 6.10, Proposition 7.2 (p. 1082), and the paragraph after Proposition 7.4 (p. 1083), which lists the four products \(Z([0,1]_\rho)\times\rho\), \(Z([0,1]_\rho)\times\rho\nu_\rho\), \(L([0,1]_\rho)\times\rho\), \(L([0,1]_\rho)\times\rho\nu_\rho\) as a special case treated separately, with a reference to Lapid and Mínguez, Lemma A.6.
