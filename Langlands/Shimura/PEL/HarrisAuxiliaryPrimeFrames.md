# Integral prime frames at almost all auxiliary primes for the global Harris lattice

## Setup

Let \(D\) be the Harris central simple unitary datum over the CM extension \(K/E\), with algebra
\(A\) of dimension \(n^2\) over \(K\) and signature charts \(C\). Write
\(L=\)`D.harrisHodgePELIntegralLattice C`, the integer lattice in \(A\) on which the Harris PEL
form \(\psi=\)`D.harrisHodgePELForm C` is integer-valued, and
\(O=\)`D.harrisHodgePELIntegralOrder C`, the integral order of the Harris PEL algebra, which
carries \(L\) into itself by left multiplication
(`harrisHodgePELIntegralOrder_mul_mem_integralLattice`). For a prime \(\ell\) write
\(\iota_\ell\colon A\to\mathbb Q_\ell\otimes_{\mathbb Q}A\), \(a\mapsto1\otimes a\), and
\(L_\ell\), \(O_\ell\) for the \(\mathbb Z_\ell\)-spans of \(\iota_\ell(L)\), \(\iota_\ell(O)\)
(`padicSpan`).

## Completed integers

- `adicCompletionEquiv_mem_adicCompletionIntegers_iff ℓ z`: the identification
  `Padic.adicCompletionEquiv` of \(\mathbb Q_\ell\) with the completion of \(\mathbb Q\) at
  \(\ell\) (`rationalPrimePlace ℓ`) carries \(z\) into the completed integers exactly when
  \(z\in\mathbb Z_\ell\).
- `padicMatrixChart_mem_integralMatrixOrder_iff b ℓ hc y`: let \(b\) be a \(\mathbb Q\)-basis of
  \(A\) and \(c\) an unramified chart at \(\ell\) that is integral in \(b\)
  (`UnramifiedChart.isIntegralIn`). Then \(y\in\mathbb Q_\ell\otimes A\) has chart image
  `padicMatrixChart c.charts y` in the integral matrices \(\prod_{w\mid\ell}M_n(\mathcal O_w)\)
  (`integralMatrixOrder`) exactly when all coordinates of \(y\) in the base-changed basis lie in
  \(\mathbb Z_\ell\).
- `mul_mem_padicSpan p O L hOL ha hx`: if a \(\mathbb Z\)-submodule \(O\subseteq A\) carries a
  \(\mathbb Z\)-submodule \(L\) into itself by left multiplication, then every element of the
  \(\mathbb Z_p\)-span of \(\iota_p(O)\) carries the \(\mathbb Z_p\)-span of \(\iota_p(L)\) into
  itself.

## Auxiliary frame primes

`IsAuxiliaryFramePrime D C ℓ` holds when

1. \(K\) is unramified at \(\ell\) (`IsUnramifiedAt`), and there are place charts
   `charts : PlaceCharts K A (rationalPrimePlace ℓ) n` such that
2. every \(a\in\mathbb Q_\ell\otimes A\) whose chart image is integral lies in \(O_\ell\), and
3. \(L_\ell\) is self-dual for the base change \(\psi_\ell\)
   (`D.harrisHodgePELFormBaseChange C ℚ_[ℓ]`): \(x\in L_\ell\) if and only if
   \(\psi_\ell(x,y)\in\mathbb Z_\ell\) for all \(y\in L_\ell\).

`exists_finset_isAuxiliaryFramePrime D C` proves that there is a finite set \(T\) of natural
numbers such that every prime \(\ell\notin T\) satisfies `IsAuxiliaryFramePrime D C ℓ`.

## The frame

Let `P`, `W`, `i`, `μ`, `compatibility` and the geometric point `t` be as for
`geometricChartPrimeFrame` in `Langlands.Shimura.PEL.HarrisIntegralPrimeFrameGeometric`: an
abelian scheme \(Y\) over a quasi-separated scheme \(S\) with a dual witness, a rational action
\(i:A\to\operatorname{End}^0(Y)\), a homomorphism \(\mu:Y\to\)`W.dual P`, and
\(t:\operatorname{Spec}\Omega\to S\) with \(\Omega\) algebraically closed of any characteristic.
Let \(p\) be a prime and write \(T_pY_t\) for the integral prime Tate image at \(t\).

`auxiliaryPrimeFrame D C P W i μ compatibility t hgood hμ hiso hcompat horder hdim hp` assumes

- `hgood`: `IsAuxiliaryFramePrime D C p`;
- `hμ`: \(\mu\) is a polarization;
- `hiso`: the class of \(\mu\) in the homomorphisms localized at \(p\) is a quasi-isogeny there;
- `hcompat`: the rationalization of \(\mu\) is compatible with \(i\) for the positive involution
  of the Harris PEL algebra (`IsInvolutionCompatible` for `auxiliaryStarRing D C`);
- `horder`: every \(a\in O\) acts through an endomorphism localized at \(p\): \(i(a)\) is the
  image of some element of `EndP p Y`;
- `hdim`: \(Y\) has relative dimension \([E:\mathbb Q]\,n^2\);
- `hp`: \(p\) is a unit in \(\Gamma(S,\top)\);

and returns a prime frame \(f\) (`PrimeWeilHom0Frame` for the rationalization of \(\mu\) and
\(\psi\)) with \(f(x)\in T_pY_t\iff x\in L_p\) for all \(x\in\mathbb Q_p\otimes A\). Since the
frame is bijective, this says that \(f\) carries \(L_p\) onto \(T_pY_t\).

With `exists_finset_isAuxiliaryFramePrime`, this gives integral frames for the single global
lattice \(L\) and order \(O\) at every prime outside a finite set at which \(p\) is invertible on
the base, in place of a prime-local datum chosen separately at each prime.

## Source

Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992),
§5, formulates his moduli problem at a prime \(p\) at which the algebra is a product of matrix
algebras over unramified extensions of \(\mathbb Q_p\), with an order whose \(p\)-adic completion
is a maximal order, and with a lattice in the completed module that is self-dual for the
alternating form and preserved by the order. In `IsAuxiliaryFramePrime`, condition
2 says that \(O_\ell\) contains the maximal order \(\prod_{w\mid\ell}M_n(\mathcal O_w)\) of the
chart, and condition 3 is the self-duality of \(L_\ell\); these are the hypotheses of
`geometricChartPrimeFrame` for the global lattice \(L\) and order \(O\), and the module shows
that they hold at all but finitely many primes.

## Proof

`adicCompletionEquiv_mem_adicCompletionIntegers_iff` follows from
`PadicInt.coe_adicCompletionIntegersEquiv_apply` and
`PadicInt.coe_adicCompletionIntegersEquiv_symm_apply`, which say that the identification of
\(\mathbb Z_\ell\) with the completed integers is the restriction of that of \(\mathbb Q_\ell\)
with the completion; the statement is first proved for a prime given as an element of
`Nat.Primes`. `padicMatrixChart_mem_integralMatrixOrder_iff` writes the chart as
`chartEquiv` after the change of coefficients along that identification, applies `hc`, and
compares coordinates by `repr_changeCoefficients`. `mul_mem_padicSpan` is a double span
induction from \((1\otimes o)(1\otimes y)=1\otimes oy\).

For `exists_finset_isAuxiliaryFramePrime`, let \(b_0\) be the \(\mathbb Q\)-basis of \(A\)
obtained from an integral basis of \(K\) and a \(K\)-basis of \(A\).
`HarrisClozel.exists_finset_integralUnramifiedChart` gives a finite set \(S_1\) outside which
\(K\) is unramified and there is an unramified chart integral in \(b_0\). Since \(O\) is a full
lattice in \(A\), `exists_nsmul_le_of_fg` gives \(d_1>0\) with
\(d_1\operatorname{span}_{\mathbb Z}(b_0)\subseteq O\), and `exists_padicSpan_selfDual`
(with `harrisHodgePELForm_nondegenerate` and `harrisHodgePELIntegralLattice_isInteger`) gives
\(d_2>0\) such that \(L_\ell\) is self-dual for \(\ell\nmid d_2\). Take
\(T=S_1\cup\{0,\dots,d_1+d_2\}\). For a prime \(\ell\notin T\), \(\ell\) divides neither \(d_1\)
nor \(d_2\). Condition 3 is the choice of \(d_2\). For condition 2, an element with integral
chart image has \(\mathbb Z_\ell\)-integral \(b_0\)-coordinates by
`padicMatrixChart_mem_integralMatrixOrder_iff`, so lies in the \(\mathbb Z_\ell\)-span of
\(\iota_\ell(b_0)\), which lies in \(O_\ell\) by `padicSpan_le_of_nsmul_le`.

`auxiliaryPrimeFrame` applies `geometricChartPrimeFrame` with the charts of `hgood`, the
unramifiedness of `hgood`, \(\Lambda_0=L_p\) (a full \(\mathbb Z_p\)-lattice by
`padicSpan_isLattice` and `span_range_tensorMk`), the acting set \(O\), and:
stability of \(L_p\) under elements with integral chart image, since such elements lie in
\(O_p\) by condition 2 and \(O_p\) preserves \(L_p\) by `mul_mem_padicSpan`; self-duality from
condition 3; and the spanning hypothesis on \(O\) from condition 2.
