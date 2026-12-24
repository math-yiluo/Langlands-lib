# Product of the normalized local factors

`Langlands.Endoscopy.TransferFactor.Global.globalProduct` proves
`GlobalProductStatement`. The calculation follows Langlands and Shelstad,
*On the definition of transfer factors*, §6.3, (6.3.2), and §6.4,
Theorem 6.4.A and Corollary 6.4.B. It uses the individual product statements,
the duality and localization hypotheses, the geometric realization, and
the pairing, orbit and independence statements specified there.

The helpers `HasFiniteProduct.map`, `.mul` and `.div` transport the
finite multiplicative support together with the product equality.
For each rational torus presentation, `RootProductStatement` gives the
products of $\Delta_{II}$ and $\Delta_{IV}$, and `TorusProductStatement`
gives those of $\Delta_I$ and $\Delta_2$. Mapping the units and real
values to $\mathbb C$ and multiplying yields product one for `PairData.part`.

For a pair $a$, evaluate global Tate–Nakayama duality on the simply
connected preimage torus at its class and dual component. This gives a
unit $x$ witnessing `HasDValue`. The uniqueness conclusion of
`AdelicIndependenceStatement` identifies $d(a)$ with its complex value.
Do the same for $b$, obtaining $y$. Localization on the quotient torus
gives a finitely supported product of local pairings (support taken
relative to one) and identifies it as an adelic pairing value.
`AdelicPairingStatement` computes this value as $y/x$. Thus multiplying
it by the quotient of the two rational parts gives $d(b)/d(a)$.

Finally `IsNormalizedFamily` gives a rational reference $r$, base values
with product one and, for each $\delta$ of which $\gamma_H$ is an adelic
image, pair data $a$ for $(\gamma_H,\delta)$, pair data $b$ for the
reference pair and relative data $m$, with the pointwise expression
$\Delta_v(\gamma_H,\delta_v)=\mathrm{base}(v)\cdot m.\mathrm{factor}(v)$
at every place. By the second conclusion the product is
$d(r)/d(\gamma_H,\delta)$, which is `deltaWith` for $r$; the comparison
of `deltaA` with `deltaWith` in `AdelicIndependenceStatement` identifies
it with the adelic factor $\Delta_{\mathbb A}(\gamma_H,\delta)$. The
finite-place comparisons in the family hypothesis certify the meaning of
the family; the product calculation uses only the pointwise expression.
