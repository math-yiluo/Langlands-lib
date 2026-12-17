# Geometric Frobenius and the character on local twists

Fix a torus $T$ over a nonarchimedean local field $F$. Let $K$ be
the separable closure, $I$ inertia in $\Gamma=\mathrm{Gal}(K/F)$
and $Y$ the geometric cocharacter lattice. Take a lift $g$ of
**geometric** Frobenius, the inverse of the residue cardinality power map.

The data for `GeometricTorusClassStatement` include maps

$$
 T(K)^I \xrightarrow{j} R \xrightarrow{\varphi} P
       \xrightarrow{q} Y_I
$$

and an automorphism $s$ of $P$. In the Picard application $j$ extends
points to the completion of the maximal unramified field, $\varphi$
takes their classes and $q$ takes components.

`IsKottwitzComponentMap` is the compatibility required on these points.
For $a_0\in T(K^I)$ mapping to $a\in T(K)^I$, if $x\in Y$ represents
$\kappa_T(a_0)$ in the coinvariants for the kernel of restriction to
$K^I$, then $q(\varphi(j(a)))$ is the class of $x$ in the coinvariants
for the kernel of the residue action. Expressing this using the same
$x$ avoids any choice of identification of the two quotient types.

Assume the following comparison maps are given.

* `IsFrobeniusComparison` specifies the isomorphism $e$ from local
  first cohomology to torsion in the twists $P_s$. It takes a cocycle
  trivialized on inertia to the twist class of its value at $g$ via
  $\varphi j$.
* An isomorphism $c:P_s\to Y_\Gamma$ takes the twist of $p$ to
  $[x]_\Gamma$ whenever $q(p)=[x]_I$. The map $c_t$ is its restriction
  to torsion. These are the two formulas in
  `Ngo.Counting.FrobeniusCoinvariantsStatement`.
* `LocalDuality.IsTorusClassMap` specifies the isomorphism $d$ from
  local first cohomology to $(Y_\Gamma)_{\rm tors}$ using evaluation cups.

The assertion is that $c_t(e(y))=d(y)^{-1}$ in multiplicative notation
for every class $y$. Thus evaluation at a fixed dual point $\kappa$ on
the geometric side equals evaluation at $\kappa^{-1}$ on the arithmetic
side. These maps and the component compatibility are hypotheses. This
module does not assert their existence for a particular integral model.

## Derivation

After killing inertia, a cocycle $z$ satisfies
$z(g)=g(z(g^{-1})^{-1})$. Equivariance of the torus Kottwitz map
followed by the full coinvariant projection removes the action of $g$.
The remaining inversion gives the stated formula from the arithmetic
evaluation in `ArithmeticTorusClassStatement`. This argument concerns
the choice of Frobenius and leaves the direction of the transporter
unchanged. The module states the comparison without proving it.

* Waldspurger E, `waldspurger-endoscopie-changement-caracteristique-preprint`, §§1.2–1.3 pp. 6–7 and §1.8 pp. 12–14, SHA-256 `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`.
* Kaletha and Prasad, `kaletha-prasad-2023-bruhat-tits-new-approach`, §11.1 Proposition 11.1.1 p. 421, SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
