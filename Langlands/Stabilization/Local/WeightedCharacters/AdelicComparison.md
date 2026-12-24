# Global weighted character transfer on adelic spectral labels

`AdelicComparisonStatement` applies the relevant case of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.9, pp. 1200–1203,
to `Spectral.AdelicProperLevi.Values.Comparison`. It is a consequence of
`GlobalTransferStatement` with the following changes of presentation.

The ambient object is an `AdelicTwist` over a number field with a proper
rational Levi `P`, a level $V$, and the family of relevant elliptic data at
that level. For each allowed target label $l=(\nu,c)$ and source pair
$p=(\nu',c')$ over it, `MapsTo` imposes both the relation of infinitesimal
characters and the spherical transfer. Use `TransferIntegral` for the data
of X.4.9 on this pair, including its test, common quotient measures,
quasi-automorphic family and `ParameterImage`. `Labels` realizes the two
outside labels by the Satake values on all away double cosets in the same
spherical system. It identifies the group of the source with the model
used for the source parameter. The target model is the one specified by
`P`.

For the series $s$ of this datum, `StableTerms` identifies the individual
stable characters (2) with the values $b(y)$ of the stable part at a
parameter $y$. The contributing upper translates inject into the fixed
lifts $x$ with $y=s.\mathrm{project}(x)$. One matches the ambient and
bottom endoscopic data and their coefficients. Terms outside the image
must contribute zero. Thus the sum in (3) becomes `Spectral.centralSum`
with the $i_{M'}$ coefficient on **each lift**, including when several
lifts have the same image. There is no extra global or Weyl factor.

For the ordinary side, let $a_i$ be the coefficients of the transfer row
at $p$ and $L$ the adelic `LeviCharacter` at $l$. `OrdinaryTerms` gives
a finite set $U$ containing the active indices for $L$ and $a$, a bijection
of Levi indices and measure preserving identifications of the imaginary
quotients. In these coordinates the scalar factor is $L.r$ and the
induced invariant character before integration is almost everywhere
$$
 \sum_{i\in U} a_i\, L.\mathrm{localValue}(i,\tilde L,\lambda).
$$
Here `localValue` uses residual spectral parameter and height zero, as in
(1). The convergence of each constituent permits termwise integration,
giving the spectral evaluation $\sum_i L.\mathrm{value}(i)a_i$.

The conclusion compares these two presentations for every matching
source pair. The realization of the spectral rows and the finite active
set are inputs. No spectral induction identity for the proper Levi is
needed to deduce the comparison.
