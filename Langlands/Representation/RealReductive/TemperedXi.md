# Tempered representations by domination of coefficients by \(\Xi\) on \({}^0G\)

The module `Langlands.Representation.RealReductive.TemperedXi` defines temperedness of a
Hilbert representation of a linear real reductive group by Harish-Chandra's spherical function
\(\Xi\): every \(K\)-finite matrix coefficient is bounded in absolute value on \({}^0G\) by a
multiple of \(\Xi\). This is the definition of Knapp 1986, §VII.11, and condition (d) of his
Theorem 8.53. The module
`Langlands.Representation.RealReductive.Tempered` defines the \(L^{2+\varepsilon}\) form
`IsTempered`, Knapp's condition (a); the design note
`notes/representation/real-reductive-groups-design.md` lists both under item D7.1 and the
module `Tempered`. The \(\Xi\) form is in this separate module, which imports `Tempered` and
`Langlands.Representation.RealReductive.SphericalFunction` and leaves both unchanged.

Throughout, `R : RealReductiveGroup 𝔸 G` is a linear real reductive group with the binders of
`Tempered`, `π : HilbertRepresentation G` a jointly continuous representation of \(G\) on a
complex Hilbert space \(V\), and `d : R.IwasawaCoordinates` a choice of Iwasawa coordinates
(module `SphericalFunction`).

## The definition

Write \(K=\) `R.maximalCompact`, \({}^0G=\) `R.zeroGroup`, and \(V_K\) for the submodule
`Langlands.Archimedean.kFiniteVectors (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact`
of \(V\), exactly as in `HasLpCoefficients`: the vectors whose \(K\)-orbit spans a
finite-dimensional subspace. Write \(\Xi=\) `RealReductiveGroup.sphericalXi d`.

`IsTemperedXi R π d` is the conjunction of

- `IsUnitaryOnZeroGroup R π`: every \(\pi(g)\) with \(g\in{}^0G\) preserves the inner product;
- for all \(v,w\in V_K\) there is a real \(C\) with
  \[
  |\langle v,\pi(g)w\rangle|\le C\,\Xi(g)\qquad\text{for every }g\in{}^0G .
  \]

The constant depends on \(v\) and \(w\). Since \(\Xi>0\) (`sphericalXi_pos`), such a \(C\) is
automatically nonnegative, by evaluation at \(g=1\) (`nonneg_of_norm_coefficient_le`).
Knapp's inner product \((x,y)\) is linear in its first variable and Mathlib's
\(\langle y,x\rangle\) in its second; for the same Hermitian form on \(V\) the two are related
by \((x,y)=\langle y,x\rangle\), so \(\langle v,\pi(g)w\rangle\) is Knapp's coefficient
\((\pi(g)w,v)\), with \(\phi=w\) and \(\psi=v\). In any case only absolute values enter the
condition. Irreducibility and admissibility are not part of the definition, and no measure
enters it.

## The spherical function

In the coordinates `d`, every \(g\in G\) is uniquely \(g=\exp(H(g))\exp(Y)k\) with \(H(g)\) in
the maximal abelian subspace \(\mathfrak a=\) `d.split` of \(\mathfrak p\), \(Y\) in the sum
\(\mathfrak n\) of the positive restricted root spaces (`R.iwasawaNilpotentSpace`) and
\(k\in K\); \(H\) is `d.projection`. The linear form \(\rho=\) `d.rho` is
\(X\mapsto\tfrac12\operatorname{tr}(\operatorname{ad}X|_{\mathfrak n})\), half the sum of the
positive restricted roots counted with multiplicity, and
\[
\Xi(g)=\int_K e^{\rho(H(kg))}\,dk
\]
with Haar measure of total mass one on \(K\). This is Wallach 1988, 3.6.1 (3) (printed p. 92),
\(\Xi_\mu(g)=\int_K a(kg)^{\mu+\rho}\,dk\) for \(g=n(g)a(g)k(g)\), at \(\mu=0\), which is
Wallach's \(\Xi\) of 4.5.3 (printed p. 125); since \(A\) normalizes \(N\), the \(A\)-factor is
the same in the orders \(NAK\) and \(ANK\).

It is also Knapp's \(\varphi_0^G\). Knapp 1986, (7.41) (printed p. 186), defines
\(\varphi_\nu^G(g)=\int_K e^{-(\nu+\rho_p)H_{\mathrm{Kn}}(g^{-1}k)}\,dk\), where
\(x=\kappa(x)\exp H_{\mathrm{Kn}}(x)\,n\) is the decomposition \(G=KAN\). If
\(g^{-1}k=\kappa\exp(X)n\), then \(k^{-1}g=\exp(-X)\,(\exp(X)n^{-1}\exp(-X))\,\kappa^{-1}\), so
\(H(k^{-1}g)=-H_{\mathrm{Kn}}(g^{-1}k)\); the substitution \(k\mapsto k^{-1}\), which preserves
the Haar measure of the compact group \(K\), turns \(\varphi_0^G(g)\) into \(\Xi(g)\). This
identification is a remark of this page; the Library does not state it.

## The role of `d`

\(\Xi\) is defined through the Iwasawa coordinates `d`: a maximal abelian subspace
\(\mathfrak a\subseteq\mathfrak p\), a regular element of \(\mathfrak a\) that fixes the positive
restricted roots and hence \(\mathfrak n\) and \(\rho\), and the homeomorphism
\(\mathfrak a\times\mathfrak n\times K\to G\), whose forward map is fixed as `iwasawaMap`.
Mathematically \(\Xi\) does not depend on this choice. It is left \(K\)-invariant by invariance
of the Haar measure and right \(K\)-invariant because \(H(gk)=H(g)\); two choices of
\(\mathfrak a\) and of a positive system are conjugate under \(K\), and conjugation by
\(k_0\in K\) transports \(H\) and \(\rho\), so the two functions differ by
\(g\mapsto k_0^{-1}gk_0\), under which \(\Xi\) is invariant. This module does not prove the
independence. `IsTemperedXi` therefore takes `d` as an argument, and the module does not show
that `IsTemperedXi R π d` and `IsTemperedXi R π d'` agree for two coordinates `d` and `d'`.

## Why the bound is taken on \({}^0G\)

As in `IsTempered`, `π` is asked to be unitary only on \({}^0G\), the group of \(g\in G\) with
\(\chi(g)^2=1\) for every continuous homomorphism \(\chi:G\to\mathbb R^\times\). A twist
\(g\mapsto\chi(g)\pi(g)\) by a continuous character \(\chi:G\to\mathbb R_{>0}\) does not
change the restriction of `π` to \({}^0G\), so it keeps unitarity on \({}^0G\) and the bound,
but it can destroy any bound on \(G\). For \(G=GL_1(\mathbb R)\): \(\mathfrak g=\mathfrak p=
\mathfrak a=\mathbb R\) has no restricted roots, so \(\mathfrak n=0\), \(\rho=0\) and
\(\Xi\equiv1\); \({}^0G=\{\pm1\}\), and the character \(x\mapsto|x|\) satisfies the bound on
\({}^0G\) with \(C=1\), but \(|x|\) is not bounded by a multiple of \(\Xi\) on \(G\). Likewise
for \(G=GL_n(\mathbb R)\): the positive scalars \(A_G\) are central, their Lie algebra
\(\mathbb R\cdot1\) lies in \(\mathfrak a\) and acts by zero in the adjoint representation, so
\(\rho\) vanishes on it, \(H(ga)=H(g)+\log a\) for \(a\in A_G\), and \(\Xi\) is invariant under
\(A_G\); a coefficient whose absolute value grows along \(A_G\), such as that of
\(|\det|^s\) with \(s\neq0\) real, is not dominated by a multiple of \(\Xi\) on \(G\). The
group \(K\) lies in \({}^0G\), so the condition depends only on the restriction of `π` to
\({}^0G\) (see the Markdown of `Tempered`, which explains the inclusion; neither module
states it).

Knapp's definition on p. 198 asks for the bound on all of \(G\) and does not include
unitarity. The remarks after Theorem 8.53 note that an irreducible admissible representation
with the equivalent properties (a)–(d) is infinitesimally equivalent with a unitary
representation. `IsTemperedXi` includes `IsUnitaryOnZeroGroup` so that it has the same form as
`IsTempered`.

## Comparison with `IsTempered` and with S2.8

`IsTempered R π μ` (module `Tempered`) asks unitarity on \({}^0G\) and that the same
coefficients \(g\mapsto\langle v,\pi(g)w\rangle\), \(v,w\in V_K\), lie in \(L^p({}^0G,\mu)\)
for every real \(p>2\). It takes an arbitrary measure `μ` on the Borel σ-algebra of
\({}^0G\), while `IsTemperedXi` takes no measure and depends on the coordinates `d`. Only for
a Haar measure `μ` of \({}^0G\), the measure intended in `Tempered` and in §2.6 of the design
note, is `IsTempered R π μ` Knapp's condition (a) of Theorem 8.53 on \({}^0G\), the
\(L^{2+\varepsilon}\) property (1) of tempered representations (§VII.11, p. 198). For other
measures the two predicates can differ: for the Dirac measure at \(1\) every continuous
coefficient lies in every \(L^p\), so `IsTempered` holds for every representation unitary on
\({}^0G\), for instance the trivial representation of \(SL_2(\mathbb R)\), where
\({}^0G=G\); its coefficient \(g\mapsto\langle v,v\rangle\) with \(v\neq0\) is a nonzero
constant, and no multiple of \(\Xi\) bounds it, because \(\Xi\in L^{2+\varepsilon}(G)\) by
Knapp's (7.48) while \(G\) has infinite Haar measure, so \(\Xi\) is not bounded below by a
positive constant.

For a Haar measure, Knapp proves (d) \(\Rightarrow\) (a) from (7.48) (printed p. 188),
\(\varphi_0^G\in L^{2+\varepsilon}\) for every \(\varepsilon>0\), and (a) \(\Rightarrow\) (d)
for irreducible admissible representations through his condition (b) on the leading
exponents and his condition (c), infinitesimal equivalence with a subrepresentation of a
representation induced from a discrete series with imaginary parameter. This module states
neither direction. Statement S2.8 `TemperedLpXiStatement` of the design note (scope: inner
type) is the equivalence of `IsTempered` and `IsTemperedXi` for irreducible admissible unitary
`π`, with `IsTempered` taken for the Haar measure of §2.6; this module does not contain it.

The definition in §2.6 of the design note writes the bound as
\(C\,\Xi(g)(1+\sigma(g))^r\) with \(\sigma(k\exp X)=|X|\) the Cartan length. Since
\(1+\sigma\ge1\), the bound \(C\,\Xi(g)\) of `IsTemperedXi` implies it for every \(r\ge0\).
`IsTemperedXi` follows Knapp's definition and his condition (d), without the polynomial
factor; this module does not define the weaker variant.

## The lemmas

For a pair \(v,w\in V\), write \(B(v,w,C)\) for the bound
\(|\langle v,\pi(g)w\rangle|\le C\,\Xi(g)\) for all \(g\in{}^0G\). These lemmas need no
\(K\)-finiteness.

- `isTemperedXi_iff`: unfolds `IsTemperedXi`.
- `nonneg_of_norm_coefficient_le`: \(B(v,w,C)\) implies \(C\ge0\); at \(g=1\),
  \(0\le C\,\Xi(1)\) and \(\Xi(1)>0\) (`sphericalXi_pos`).
- `norm_coefficient_zero_left_le`, `norm_coefficient_zero_right_le`: \(B(0,w,0)\) and
  \(B(v,0,0)\).
- `norm_coefficient_add_left_le`, `norm_coefficient_add_right_le`: \(B(v_1,w,C_1)\) and
  \(B(v_2,w,C_2)\) give \(B(v_1+v_2,w,C_1+C_2)\), and likewise in the second variable, by
  additivity of the inner product and of \(\pi(g)\) and the triangle inequality.
- `norm_coefficient_smul_left_le`, `norm_coefficient_smul_right_le`: \(B(v,w,C)\) gives
  \(B(cv,w,|c|C)\) and \(B(v,cw,|c|C)\) for \(c\in\mathbb C\), since
  \(\langle cv,x\rangle=\bar c\langle v,x\rangle\), \(\langle v,cx\rangle=c\langle v,x\rangle\)
  and \(|\bar c|=|c|\).
- `exists_norm_coefficient_le_of_mem_span`: if every pair \(v\in s\), \(w\in t\) satisfies
  \(B(v,w,C)\) for some \(C\), then so does every pair \(v\in\operatorname{span}s\),
  \(w\in\operatorname{span}t\). The proof is induction on the span (`Submodule.span_induction`),
  first in \(w\) for fixed \(v\in s\), then in \(v\), with the four lemmas above.
- `IsTemperedXi.isUnitaryOnZeroGroup`, `IsTemperedXi.exists_norm_coefficient_le`: the two
  parts of the definition, the second for given \(v,w\in V_K\).
- `IsTemperedXi.exists_nonneg_norm_coefficient_le`: the constant for \(v,w\in V_K\) can be
  chosen with \(C\ge0\).
- `isTemperedXi_of_span`: if `π` is unitary on \({}^0G\), \(V_K\) lies in the spans of sets
  \(s\) and \(t\), and every pair \(v\in s\), \(w\in t\) satisfies a bound \(B(v,w,C)\), then
  `IsTemperedXi R π d`. So it suffices to bound the coefficients of a set of vectors whose
  span contains \(V_K\).

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton Mathematical Series 36, Princeton University Press, 1986: §VII.8, (7.41),
  printed p. 186 (PDF p. 200), the spherical functions \(\varphi_\nu^G\); (7.48), printed
  p. 188 (PDF p. 202), \(\varphi_0^G\in L^{2+\varepsilon}\); §VII.11, printed p. 198 (PDF
  p. 212), the definition of tempered representations by domination by \(\varphi_0^G\) and
  property (1); §VIII.14, Theorem 8.53, printed p. 260 (PDF p. 274), conditions (a) and (d).
  Source ID `knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
  `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988: 3.6.1 (3), printed p. 92
  (PDF p. 112), \(\Xi_\mu(g)=\int_K a(kg)^{\mu+\rho}\,dk\); 4.5.3, printed p. 125 (PDF
  p. 145), \(\Xi=\Xi_0\). Source ID `wallach-1988-real-reductive-groups-i`, PDF SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
