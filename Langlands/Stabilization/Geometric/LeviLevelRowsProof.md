# Proof of the two proper Levi identities

`Langlands.Stabilization.Geometric.leviLevelRows` proves
`LeviLevelRowsStatement`. The calculations are those of the last part of
the proof of Proposition 10.3 in James Arthur, *A stable trace formula I.
General expansions*, Doc. Math. 7 (2002), §10, pp. 139–141. Fix an
enlargement $Y$, a selection $U$ of proper data, a weight $r_M$ and
a test $g$ satisfying `LeviLevelInputs`. The support conclusions concern
the products with the values on this test.

## Endoscopic pairing

The first part of `leviDatumRows` separates the selected proper data
from the identity row, which occurs precisely in the quasi-split case.
Apply it in the elliptic range with $J=\Delta(M,S,\zeta)$ and the value
`leviEndoscopicValue rM g`. Its two
finiteness hypotheses are the fields `proper` and `identity` of
`LeviLevelInputs`, restricted to the selected pairs and to $J$. This gives
the support of the rows. The identity coefficient
`residualCoordinates .elliptic δ.1 δ.2` is definitionally `bEll h δ`, and
`pairValue` is the `Option.elim` in `leviDatumSum`. After a case split on
quasi-splitness the sum is therefore `leviDatumSum`, and
`leviEndoscopicRegrouping`, applied to all fields of `LeviLevelInputs`,
identifies it with
$\sum_\gamma (\sum_{k} a^{M,E}_{\rm ell}(\gamma k)r^G_M(k)) g(\gamma)$.
For the support of this pairing, write the coefficient as a sum over all
classes $k$ with the indicator of $K^{V,E}_{\rm ell}(M,S)$, and distribute
the factor $g(\gamma)$ over it (no finiteness is needed in $\mathbb C$). If
the product is nonzero, some term is nonzero, its class $k$ lies in the
class set, and $(\gamma,k)$ lies in the finite set of the field
`ordinary`. So the support lies in the projection of that set.

## Stable pairing

Assume quasi-splitness, `StableLarge g sM`, and finite support of the
stable evaluation on each row. The lemma `eval_identity` discards the
proper rows, on which the stable
value is zero, and keeps the unique quasi-split label. `fibre_sum` treats an
injection $k:X\to Z$, weights $b$ on $Z$, values $v$ on $X$, and the fibre
sum $w(z)=\sum_{k(x)=z}v(x)$. Then $w(k(x))=v(x)$ and $w$ vanishes off the
range of $k$. If every nonzero $b(k(x))v(x)$ has $k(x)$ in a subset $t$ of
$Z$, and $bw$ has finite support on $t$, then $b(k(x))v(x)$ has finite
support and the sum of $bw$ over $t$ equals the sum of $b(k(x))v(x)$ over
$X$.

Here $k(\delta,\ell)=\delta\ell$ (`productE`, injective), $t$ is the stable
basis $\Delta(M,S,\zeta)$, $b$ is `bEll h`, and $v(\delta,\ell)$ is the
indicator of the stable unramified classes at $\ell$, times $s_M(\ell)$,
times $g^E(\delta)$. The finiteness hypothesis is the one assumed on the
identity row. `coefficientRecursion` with the field `elliptic` puts every
$x$ with $b_{\rm ell}(x)\neq0$ in the extended elliptic set
$\Delta^E_{\rm ell}$. For a contributing pair, `StableLarge` then gives
admissibility of $\delta\ell$, and the field `smaller` forces
$\delta\ell\in\Delta(M,S,\zeta)$, since otherwise $b_{\rm ell}(\delta\ell)=0$.
Moreover $\ell$ belongs to $L^{V,E}_{\rm ell}(M,S)$ with witness $\delta$, so
the indicator of the stable classes can be replaced by the indicator of
$L^V_{\rm ell}(M,S)$, which defines `leviStableCoefficient`. Finally
`project_sum` sums first over $\ell$ and projects the finite support onto
$\delta$. This gives the finite support of the stable coefficient pairing
and its equality with the evaluation.
