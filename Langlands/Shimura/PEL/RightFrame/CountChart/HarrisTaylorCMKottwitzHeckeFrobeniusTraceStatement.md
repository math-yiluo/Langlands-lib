# The unrestricted Hecke–Frobenius comparison on the normalized Harris CM tower

`CountChart.CMHarrisKottwitzHeckeFrobeniusTraceStatement` is the alternating
trace comparison before projection to any automorphic representation. This
module states the comparison. It uses the tower of `HarrisTaylorCMWeilLevel`
and the local trace of [`RightFrame`](../HarrisTaylorCMKottwitzHeckeTraceReduction.md).

Fix Harris signature charts for the given CM section, the geometric and
sheaf data in the definition, a small level \(U\), and an algebraic
coefficient representation \(\rho\) over \(K\). Assume that the algebra is
a division algebra, that \(3\le n\) or there is a second real place, and
that \(\rho\) is absolutely irreducible. Write \(J\) for the ordinary level
`(inverseOpposite U.obj).subgroup`. For **every** finite presentation
\(h=\sum_{g\in s}c(g)[JgJ]\) with coefficients in \(K\), there is a finite
exceptional set of rational primes. For every prime \(p\) outside that set
unramified in \(F\), every chart and splitting \(J=L_p\times K^p\) in the
statement, every \(\theta:\mathbf C\to\overline{\mathbf Q}_p\), and every
\(j>0\), use any degree-\(j\) test datum at
\(\theta_c=\theta\circ\mathrm{conj}\) and any spherical base change \(B\)
of that datum. For every coefficient place \(\lambda\mid\ell\) with
\(\ell\ne p\) and the displayed derived categories in universes `wS` and
`wR`, the asserted equality in \(K_\lambda\) is
\[
 n\sum_{i=0}^{2(n-1)}(-1)^i\operatorname{tr}(h_\lambda\circ
 \Phi_{v_\theta}^j\mid N^i_\lambda)
 =\sum_{i=0}^{2(n-1)}(-1)^i\operatorname{tr}(h_\lambda\circ
 B.\mathrm{fj}\mid N^i_\lambda).
\]
Here \(N^i_\lambda\) denotes the level-fixed part of the degree-\(i\) tower
cohomology, \(h_\lambda\) uses the completion map, and the rational spherical
function acts through the local inclusion at \(p\). The set may depend on
\(U,s,c\). It is common to all the subsequent choices, including powers and
coefficient places. The support can meet singular classes.

## Origin and normalization

Kottwitz's (5.1)–(5.3) compare the trace on virtual cohomology with the
spectral trace. The isolation of a finite part is used to pass between this
trace and the trace on a multiplicity space. The comparison here concerns
the virtual cohomology itself, with the finite test left arbitrary. Outside
a finite set the finite presentation factors with the local unit at \(p\).
Lemma 3.2 and Matsushima convert the spectral trace to the alternating
trace divided by \(N_\infty\). For the Harris signatures the distinguished
packet has size \(n\), the other real factors are definite, and the rank
condition gives the factor one from real components modulo the centre.
The Hasse-kernel multiplicity in (19.5) applies to the entire tower and
occurs on both sides of the comparison. This is a derived formulation.
In particular the signed matching in Kottwitz on p. 662 ranges over all
semisimple elements. The regular matching formula by itself only treats
the regular part.

The frame action of an ordinary label \(g\) uses \(\operatorname{op}(g^{-1})\).
The [reflex scalar comparison](../../HarrisHodgeTraceNormalization.md)
conjugates the distinguished embedding in the count. The
[generic-fibre transport](../../HarrisKottwitzGenericFibre.md) and
`harrisPlace_conjugatedBase` identify its generic place with the original
\(v_\theta\), where \(\Phi\) is geometric Frobenius.
[`countReflexExponent_eq`](../HarrisTaylorCMKottwitzCountReflexExponent.md)
gives the exponent \(j\) under the stated rank and unramifiedness assumptions.
For the [split rank-three check](../../../../../notes/harris/kottwitz-count-target-test-comparison.md),
keep the factors ordered as \((w,\bar w)\), with \(w=v_\theta\). At \(j=1\)
and multiplicities \((2,1)\), the conjugated embedding puts one copy of
\(p\) in the ordinary first factor and two in the second. The determinant
valuations are therefore \((1,2)\), also obtained by inverting the frame
valuations \((-1,-2)\). Frobenius remains at \(w\). This calculation checks
the local normalization.

## Sources

- Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties* (1992), §1, pp. 654–656 (datum, Matsushima, bad primes and Frobenius), Lemmas 3.1–3.2, p. 659, and §5, (5.1)–(5.3), pp. 661–663.
  `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- Kottwitz, *Points on some Shimura varieties over finite fields* (1992), §16, pp. 430–431, 433 (lattice and orbital tests), §19, (19.3)–(19.6), pp. 441–442 (multiplicity and inversion).
  `kottwitz-1992-points-shimura-finite-fields`, SHA-256
  `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
- Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), III.1, Lemma III.1.2(3), pp. 90–91 (trace and right action), III.2, pp. 94–95 (coefficient sheaves).
  `harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
  `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
