# Global coefficient of the simple symplectic dual

`EvenGLCoefficientStatement` covers the [pinned twist](EvenGLDatum.md) of
$GL_n$ over any number field in positive even dimension. It includes
`PinnedGLValues 2` and `PinnedGLValues 4` explicitly. In each dimension
there must exist a realization with the [scalar and sign characters](EvenGLCentres.md),
and [SimpleValues](SimpleTwist.md) must hold for every such realization.
The examples use $\tilde s=\widehat\theta$ and trivial character.

| Ambient group | Endoscopic dual | MW | Arthur | KS |
| --- | --- | --- | --- | --- |
| twisted $GL_2$ | $Sp_2(\mathbb C)$ | $1/2$ | $1/2$ | $1$ |
| twisted $GL_4$ | $Sp_4(\mathbb C)$ | $1/2$ | $1/2$ | $1$ |

In the notation of [Global](Global.md), both continuous localization kernels
have order one, so $k=1$. The fixed ambient centre $U$ is connected and the
fixed endoscopic centre $V$ consists of the two signs in it. Thus
$\tau_1(G)=1$, $\tau_1(H)=2$, $\delta=1\cdot 2^{-1}\cdot 2=1$,
$c(\kappa_G)=2$ and $b=|V/(V\cap U)|=1$. The outer image $O$ is trivial.
The action on the split character line is $-1$, giving $j=2$.

The numerical assertions use the following conventions.

* MW VI.6.2 p. 706 gives
  $i=j^{-1}c(A/\widehat H)^{-1}k\delta=1/2$.
* Arthur (3.2.4) p. 135 gives
  $\iota=c(\kappa_G)^{-1}kb^{-1}|O|^{-1}=1/2$.
  This is the twisted specialization following (3.2.6) p. 137.
* Kottwitz–Shelstad §7.4 p. 115 and Lemma 6.4.B p. 97 give
  $\iota_{\rm KS}=\tau_1(G)c(\texttt{centralQuotient})^{-1}
  c(U^0\cap Z(\widehat H))|O|^{-1}\tau_1(H)^{-1}=1$.

Here $A$ is the automorphism group, $c$ counts components, and the two
quotients in the MW and KS formulas are connected. Arthur p. 136 locates
the difference in the spectral determinant convention. The coefficient
in the KS convention is $j$ times Arthur's in these examples.

## Sources

- `arthur-2013-endoscopic-classification`, §1.2, printed pp. 9–12, (1.2.1), §3.2, printed pp. 133, 135–137, (3.2.2) and (3.2.4)–(3.2.6), SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.

- `moeglin-waldspurger-2016-twisted-stabilization-2`, VI.6.2, printed p. 706, first two displays, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, §7.4, printed p. 115, coefficient before (7.4.4), SHA-256
  `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`.
