# Uniqueness from the graph and the upper nilpotent

`wdClassInjective` proves `WDClassInjectiveStatement` for an arbitrary
topological group $W$ with a positive norm, in any fixed matrix coordinates.
`localWDClass_injective` specializes this to the full local Weil group using
`parameterForget_localWDClass`. The proof is intrinsic to the two quotients
and does not use the local correspondence or a boundedness assumption.

## Recovering an intertwiner

Take representatives $\phi,\psi$. The coordinate algebra isomorphism takes
the invertible linear map of a pair isomorphism back to an invertible matrix
$A$ intertwining both the graph representations and their monodromies.
Write $D_\rho(s)=\rho(1,s)$. The proof of `DeligneExtension.simultaneous`
uses the matrix function

$$B(s)=D_\psi(s) A D_\phi(s^{-1}).$$

Its entries are regular. Along the upper root $u(z)$ its derivative at zero
is $N_\psi A-A N_\phi=0$. Translating by $u(x)$ gives zero derivative at
every $x$, so $B(u(z))=A$. This makes $B$ invariant under right translation
by the upper root. By `DeligneExtension.Regular.extend`, applied entrywise,
$B$ extends continuously as a function of the first column. Hence
$B(s\operatorname{diag}(t,t^{-1}))$ extends continuously to $t=0$ with a
value $B_0$ independent of $s$. The same argument applies to $A^{-1}$ with
$\phi,\psi$ interchanged. The two matrix products are the identity away from
zero and thus also at zero, so $B_0$ is invertible.

Left translation by $s$ now gives $B_0D_\phi(s)=D_\psi(s)B_0$ by continuity.
Also, the diagonal matrices commute with the graph in $W\times\mathrm{SL}_2$,
so the graph intertwining identities persist at zero. Every $(w,d)$ is a
product of the graph element above $w$ and a Deligne element. Thus $B_0$
intertwines the full actions, giving equality of the original classes.
