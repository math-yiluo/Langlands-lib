# The Levi expansion of a global endoscopic weighted character

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.4.9 (3)–(5), p. 1202, first sum over ambient endoscopic
data and then reverse the order of summation. `GlobalExpansionStatement`
states this intermediate identity, including integrability of the new
integrands and linearity in the original orbital class.

For the given bottom datum $M'$, the support `P.S` consists of the
contributing central translates indexing $G'(s)$. In `GlobalExpansion`,
`transfer j` takes a class of original tests to the stable orbital quotient
`(Y j).Q` and satisfies the specified matching rows. `G j` supplies the
intermediate Levis and the height-zero stable characters for (2) in that
ambient group. `endoscopic` is (3), the sum of these stable global
characters on the transfers with coefficients $i_{M'}(\tilde G,G'(s))$.
The weights in (2) use the same quasi-automorphic parameter and decomposition
for all the ambient groups.

The intermediate data are indexed by $l$, the Levi on the dual side,
and $z$ in `S.support l`, a central translate indexing $L'$. The incidence
$L'\subset G'(s)$ is supplied by membership of $z$ in the lifts for $l$
in `G j`. Thus `upper l z` is precisely the fibre of this incidence over
$(l,z)$. `mid` is the sum (5) over that fibre with coefficient
$i_{L'}(\tilde G,G'(s))$, before identifying the fibre and rows with those
for the induced representation. The coefficient of the integral of
`term` is $i_{M'}(\hat L,\hat L')$ in (4). The factorization follows from
the barred centre orders of the three elliptic data. The reordering uses
only the finite incidence relation and `Converges` for the original stable
characters.

The indexing of the actual elliptic translates, the incidence relation and
the realizations of the transfer rows are inputs. This identity also applies
when there is no Levi space on the original side corresponding to $M'$.
It does not assert the vanishing or the transfer of (5).
