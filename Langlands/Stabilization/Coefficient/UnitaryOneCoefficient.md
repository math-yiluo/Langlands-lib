# Global coefficient for standard base change from the unitary torus

For every quadratic extension $E/F$ of number fields,
`UnitaryOneCoefficientStatement` asserts existence of the [twisted matrix
datum](UnitaryOneDatum.md) with the [permutation and sign character
coordinates](UnitaryOneCentres.md). It requires [SimpleValues](SimpleTwist.md)
for **every** realization with those coordinates.

Mok, *Endoscopic classification of representations of quasi-split unitary
groups*, arXiv v5, (4.2.4)–(4.2.5) p. 89 and (4.2.7) p. 90, gives for
standard base change, in the notation of [Global](Global.md),
\[
 \widetilde\iota(1,U_1)=\tfrac12 |V/(V\cap U)|^{-1}|O|^{-1}=\tfrac12.
\]
Here the fixed ambient centre $U$ is the diagonal torus, $V$ is its
subgroup of signs and $O$ is trivial. The two actions on the character
modules factor through the quadratic quotient. Both localization kernels
must have order one, giving $k=1$ and relative Tamagawa factors $1,2$.
On the sum coordinate $m+n$ the twist acts by negation, so $j=|1-(-1)|=2$.
The fixed signs give $c(\kappa_G)=2$ and $b=1$.

With $c$ counting components and $A$ denoting the automorphism group,
the three coefficient conclusions are
\[
 \begin{aligned}
 i_{\rm MW}&=j^{-1}c(A/\widehat H)^{-1}k\delta=1/2,\\
 \iota_{\rm Arthur}&=c(\kappa_G)^{-1}k b^{-1}|O|^{-1}=1/2,\\
 \iota_{\rm KS}&=\tau_1(G)c(\texttt{centralQuotient})^{-1}
 c(U^0\cap Z(\widehat H)) |O|^{-1}\tau_1(H)^{-1}=1.
 \end{aligned}
\]
The central factor is $\delta=1\cdot 2^{-1}\cdot 2=1$.
The formulas are MW VI.6.2 p. 706, Arthur (3.2.4) p. 135, and
Kottwitz–Shelstad §7.4 p. 115 with Lemma 6.4.B p. 97. The spectral
determinant convention on Arthur p. 136 accounts for the factor $j$
between KS and Arthur. The ordinary Kottwitz expression is outside this
twisted comparison.

## Sources

- `mok-1206-0882-v5`, arXiv v5, §2.1 pp. 7–9, (2.1.2), (2.1.9), and §4.2 pp. 89–90, (4.2.4)–(4.2.7), SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.

- `arthur-2013-endoscopic-classification`, §3.2, printed pp. 133, 135–137, (3.2.2) and (3.2.4)–(3.2.6), SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.

- `moeglin-waldspurger-2016-twisted-stabilization-2`, VI.6.2, printed p. 706, first two displays, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, §7.4, printed p. 115, coefficient before (7.4.4), SHA-256
  `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`.
