# Unitary extensions for the compact twists

In MW III.2.6, p. 336, each continuous character of the maximal compact subgroup of $D(F)$ is extended to a unitary character of $D(F)$. The choice enters both the twist of the inducing representation and the inverse character evaluated at $d$ in (1).

`UnitaryLiftStatement` makes this choice for any compact open subgroup $C$ of an abelian topological group $D$. It supplies the extension and restriction fields used by `TwistAxes`. At every continuous character of $C$ it also gives a point of the Pontryagin dual of $D$ with exactly the chosen complex values. The extension on other algebraic indices only has to restrict correctly. These extra indices carry zero spectral functionals in `InducingSquare`. There is no requirement that the choice vary multiplicatively with the character.
