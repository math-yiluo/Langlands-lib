# Comparing the two signs in the initial case

`initialSignComparison` proves [InitialSignStatement](InitialSign.md). The calculation comes from Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 120–124 and 128–129 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). In the other-type case, opposite parity at every matching block makes each `blockSign` equal to one. Unmatched blocks also contribute one, so this covers the empty product.

## A product along the chain

For the same type let $b=\rho_{\rm GL}$ and $n=2\alpha+1$. Fix a [Setting](NeighborSign.md) and a highly non-tempered summand $\pi$. Write $P(d)$ and $P_0(d)$ for the ambient and smaller co-tempered pairings at the class $b$. We assume `DerivativeSystem.Criterion`, `Setting.Inputs` and `Setting.initialBlocks`. The last hypothesis says that every block in $\phi_0$ of length at least two has multiplicity one and that its full derivative on $\widehat\pi_0$ vanishes. It leaves the multiplicity at length one unrestricted.

For any Weil class, vanishing at a present block of length $d\ge 3$ gives a predecessor of length $d-2$ with a different tempered generator value by `deriv_eq_none_iff`. Since both squares equal one, the two values are negatives of one another. The correction is the same at lengths of equal parity, so $P_0(d)=-P_0(d-2)$. At length two the criterion gives $P_0(2)=-1$.

Let $D$ be the greatest length over $b$ in the full parameter $\phi=\phi_0+2(b,n)$, as in Lemma 7.2.2(3). Thus $D=n$ whenever $n$ exceeds all the old lengths over $b$, even if the old set is empty. Define $A(k)$ as the product of $-1$ over the occurrences of $(b,d)$ in $\phi_0$ with $2\le d\le k$. Set $U=1$ for even $n$. For odd $n$ take $U=P(1)$ if $(b,1)$ occurs in $\phi_0$, and $U=P(D)$ otherwise. Inserting the two GL blocks preserves the correction on the old blocks, so restriction gives $P(d)=P_0(d)$ there. Strong induction gives $P_0(d)=A(d)U$ at every old length over $b$. For each present $d\ge 2$, parity and multiplicity one give exactly one matching block in $(d-2,d]$.

If any old length over $b$ is at least $n$, the least such length equals $n$ by the predecessor relation. Otherwise `lower_sign` from [NeighborSign](NeighborSign.md) supplies $P(n)$ at the last lower neighbor, with formal value one for the empty even chain. In the empty odd chain $D=n$. Hence $P(n)=A(n)U$. Likewise $P(D)=A(D)U$ by restriction or $D=n$.

## Residual value and quotient

For odd $n$, multiplying $A(D)$ by the correction in $U$ cancels the contribution of each matching block of length greater than one. Multiset induction leaves the coefficient $-(-1)^{m_1+2}$, where $m_1$ counts the length-one blocks over $b$ in $\phi_0$. This gives `initialResidual` equal to $P(D)$. The auxiliary `Setting.initialResidual_of_intermediate` assumes the parameter and generator equalities for $\widehat\pi'$ and the formula for the character of $\tau$ from pp. 123–124. The length-one multiplicity in $\phi'=\phi_0+2(b,1)$ is $m_1+2$, so the two parity cases give exactly this coefficient. This conversion does not construct the intermediate representation.

For even $n$ the product of `blockSign` is $A(n)$. For odd $n$ the product times $A(D)$ equals $A(n)$, as every factor above $n$ occurs twice. The square-one generator relation gives $P(D)\ne 0$, allowing division to obtain $P(n)/P(D)$.

## Analytic use and example

`initialSign_extension` assumes [InitialZetaStatement](InitialZeta.md) with $q>1$, $n>0$ and all block lengths positive. For each class occurring in $\phi_0$, the spectral multiset is invariant under inversion, lies on the unit circle and contains $1$ with multiplicity one for the class $b$ and zero for every other class. The proof multiplies the analytic extensions and their eventual equalities on a punctured neighborhood by multiset induction. The number of trivial spectral classes selects the matching factors.

At $n=3$ take lengths $1,1,3,5$ over $b$. Only length five contributes $-1$. `initialSign_three` checks this directly, and `initialZeta_three` specializes the extension to the singleton spectrum $\{1\}$ at every occurrence. Under the same-type hypotheses `Setting.initial_three` gives ambient value $g_1$ and residual value $-g_1$, where $g_1$ is the tempered length-one generator on the smaller group. This example allows repeated length one and has a nonempty upper interval.
