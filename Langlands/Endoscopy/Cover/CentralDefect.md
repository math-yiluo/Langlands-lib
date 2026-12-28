# Central cocycles from the adjoint cochain

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
(2.6.2), p. 33, presents the L-group of a hypercocycle using lifts of its
second coordinate. The same presentation occurs in (3.1.4), p. 47.
`CentralDefectStatement` gives the coefficient calculation in this construction.

Take an exact sequence of integral representations
$0\to N\xrightarrow{f}Y\xrightarrow{g}M\to0$ of a topological group $\Gamma$
with locally constant action on $Y$. In the application $N$ is the coroot
lattice, $Y$ the cocharacter lattice and $M$ the algebraic fundamental group.
Thus $g^*$ includes the dual centre in the dual torus and $f^*$ projects to
the adjoint torus. Torsion in $M$ is allowed.

For a hypercocycle $(z,c)$ with $\partial c=f^*z$, `IsAdjointLift` asks for
a normalized locally constant cochain $l$ with $f^* l=c$. Such a lift exists.
For every lift there is a unique normalized locally constant two-cocycle $t$
with coefficients in the dual of $M$ satisfying `IsCentralFactor`, namely

$$
g^*t(\sigma,\delta)=z(\sigma,\delta)\,
\frac{l(\sigma\delta)}{l(\sigma)\,{}^\sigma l(\delta)}.
$$

For a second lift $k$ there is a unique normalized locally constant central
cochain $b$ with $g^*b=l^{-1}k$. If $t'$ belongs to $k$, then $t=t'\partial b$.
For each continuous homomorphism $q:W\to\Gamma$, `centralCochain` reads $b$
on $W$ with the analytic topology on the dual. The conclusion is precisely
`CoveredLGroup.IsTransition` from the twist by $t$ to the twist by $t'$.
The isomorphism for a dual extension is the one in `CoveredLGroup.Law`.
The cocycle $t$ need not have the order of the original pair.
