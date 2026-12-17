# Connected signs and restricted distributions

AGIKMS, *Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, §1.5, p. 21 describes the component groups.
The packet distribution in §1.6, pp. 21–22 has a factor $[G:G^\circ]^{-1}$.
Remark 1.6.2, pp. 22–23, compares it with Arthur's connected convention.
`ConnectedDistributionStatement` extracts two finite steps for the use of
these relations in Corollary D.1.3, pp. 180–181.

## Signs

Write $A$ for the occurrence space of a parameter $P$ and $p$ for
its projection to `P.family.Full`. `ConnectedSign` allows all of $A$
for odd special orthogonal and unitary groups. For symplectic and even
orthogonal groups it requires membership in $A^+$, the kernel of the
dimension parity map. `PresentsConnected P q` says that the additive
map $q:B\to\mathrm{Full}$ is injective with image exactly the projections
of the allowed signs.

The statement asserts this for the identity map outside the even
orthogonal case, assuming $\det(z)=1$ in the symplectic case. There adding
$z$ changes the parity without changing the projection. In the even
orthogonal case it asserts this for `evenMap` from `SOEven`, with
$\det(z)=0$. In either presentation every nonzero $x\in B$ admits a
connected sign $s$ with $p(s)=q(x)\ne 0$. This is the condition for
the strict decrease in `SplitDescentStatement`.

## Restriction of characters

Let $R$ be the full packet and $Q$ a paired family for $B$. Suppose
$s_\psi=0$ in the occurrence space, as for a tempered parameter.
Suppose a map $\rho$ from occurrences of $R$ to those of $Q$ satisfies
$R_d(q(x))=Q_{\rho(d)}(x)$ for their pairings. At a test $f$ supported
on the identity component, `RestrictsAt` is the hypothesis

$$
\sum_{\rho(d)=a}\Theta_{R_d}(f)=[G:G^\circ]\theta_a
$$

for every $a$. Here $\Theta_{R_d}$ denotes the full character evaluated
by the spectrum. The numbers $\theta_a$ are supplied separately.
Regrouping the normalized sum then gives

$$
D_P(s,f)=\sum_a Q_a(x)\theta_a
$$

for every connected sign representing $q(x)$, and the support condition
of ECR2 holds. At $s=0$ the connected value is $\sum_a\theta_a$.

In the even orthogonal comparison the index is two, and the connected
evaluations in the outer-orbit convention use the average of the test
and its outer translate (p. 23). The restriction formula is an explicit
hypothesis at the chosen test. The statement neither deduces it for an
arbitrary spectrum nor identifies an outer orbit with an individual
representation. It makes no genericity assertion for the full orthogonal
group.
