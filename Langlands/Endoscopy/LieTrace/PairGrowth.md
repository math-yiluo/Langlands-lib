# Logarithmic control before either orbital integration

Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.1(d), p. 62, gives a logarithmic bound for the two-test integral. `PairGrowthStatement` isolates the deduction on a fixed Cartan from the ordinary orbital estimate `LieKernel.OrbitalBoundStatement`, the height estimate `CartanHeightStatement` and the passage from heights to weights in `CartanWeightStatement`.

Use coherent measures over a nonarchimedean local field of characteristic zero. Let $x$ be regular in the Lie algebra of a connected reductive group, with its rational stabilizer in the chosen Levi. For a regular $z$ in its Cartan and tests $f,g$, `absoluteCartanPair` is

$$
B(z)=|D^G(z)|\int_{(T_z\backslash G)^2}
 |f(\operatorname{Ad}(p^{-1})z)g(\operatorname{Ad}(q^{-1})z)v_M(p,q)|\,dp\,dq.
$$

The value at a singular point is zero. The conclusion bounds the norm of `cartanPair` by $B$ and gives $c>0$ and a natural number $n$ such that

$$B(z)\le c\max(1,-\log |D^G(z)|)^n.$$

Both the absolute mass and the original coefficient are integrable for every additive Haar measure on the Cartan. The constants may depend on the two tests and the fixed Cartan.
