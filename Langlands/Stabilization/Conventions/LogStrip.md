# The logarithmic strip and norm-one quotient normalizations

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, VI.1.3, printed p. 595 and VII.4.1, pp. 795–796
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`),
use the dual character lattice to normalize the height component in
the Tamagawa convention. Labesse, *Nombres de Tamagawa des groupes
réductifs quasi-connexes*, §1.2, pp. 410–411 and Corollary 3.6, p. 425
(`provided-91a2235c12fa2c8ac0670f098a49fc06acb37dabc46611abd318fdb95414c108`,
SHA-256 `c7a8f1bb11ff8dcc495a0c74b04c1ced569308a6936f1ccca8d084719a355c51`),
uses a torsion correction in the split measure and defines the number
by the rational quotient in the kernel of the logarithms.

`LogStripStatement` relates two Library implementations for a connected
reductive group $G$ over a number field. Use `Elliptic.AdelicVolume` $m$
with a basis $(\chi_i)$ of the rational characters and the coordinate map
\[
 C(g)_i=\log |\chi_i(g)|_{\mathbb A}.
\]
The character torsion subgroup has order one and this basis meets
`TwistedElliptic.IsCharacterBasis`. Write $dg$ for `m.full` and $V$
for the mass of `m.quotient` on $G(F)\backslash G(\mathbb A)^1$. For
any fundamental domain $D$ for left translation by the rational subgroup
in $G(\mathbb A)$ and any measurable region $E$ in the coordinate space,
\[
 dg(D\cap C^{-1}(E))=\operatorname{vol}(E)\,V.
\]
Here $\operatorname{vol}$ is Lebesgue measure. This internal comparison
uses extended nonnegative masses and holds even before proving finiteness.
For the half-open unit box, the inverse image is `TwistedElliptic.logStrip`
for this basis and the restricted mass equals $V$.

Thus `TwistedElliptic.IsCovolume m.full t` implies `m.covolume = t`.
If `TwistedElliptic.IsConnectedTamagawa m.full` holds, `m.quotient` is
finite, its real mass is positive and that mass satisfies `HasConnectedOrder`
for the connected group. The comparison uses the cohomological order
condition in this last hypothesis. It does not prove the order formula
or identify the cohomological groups with dual-centre invariants.
