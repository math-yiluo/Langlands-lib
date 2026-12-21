# Height lattice covolumes and the absolute Tamagawa factors

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, VI.1.3, printed p. 595 and VII.4.1, pp. 795–796 (3)
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`),
distinguish the Haar choice on the height space from the Tamagawa
normalization there. For a connected reductive group $G$ the latter gives
$A_{G,\mathbb Z}=\operatorname{Hom}(X^*_F(G),\mathbb Z)$ covolume one.
With Tamagawa measure on the adeles and arbitrary height measure $dx$,
their mass $\tau^*(G)$ of $A_G G(F)\backslash G(\mathbb A)$ satisfies
\[
 \tau^*(G)=\operatorname{covol}_{dx}(A_{G,\mathbb Z})^{-1}\tau(G).
\]
The ratio $\tau(G)\tau(G_\delta)^{-1}$ occurs in VII.3.3 (1), p. 791.
Arthur, *A stable trace formula II. Global descent formulas*, §1,
printed pp. 12–14, especially (1.7) on p. 14
(`arthur-stable-trace-formula-II`, SHA-256
`1d5eab1934e698ac25225d1d2f8cc7d72cc7df258c73861b4bd8d04fbc2b5e50`),
uses the absolute Tamagawa numbers in his stable weight and discusses
their identification with the relative numbers there.

## Analytic comparison

`TamagawaMeasureStatement` uses the ordinary connected group coordinates
of `Elliptic.AdelicVolume` over a number field. Let $m$ be such a volume
with full measure $dg_0$, norm-one measure $ds_0$, integral character
basis $(\chi_i)_{i=1}^r$ and continuous lift $s$. The dual basis identifies
$A_{G,\mathbb Z}$ with the integer span of the coordinate vectors in
$\mathbb R^r$. `heightCovolume dx` is `ZLattice.covolume` of that span
for $dx$. It equals the positive scalar $b$ of $dx$ relative to Lebesgue
measure, including at rank zero.

For any full Haar measure $dg=a\,dg_0$ and s-finite norm-one measure $ds$,
`SplitsAdelic m dx ds dg` is the equality
\[
 ((v,h)\mapsto s(v)h)_*(dx\otimes ds)=dg.
\]
It holds exactly when $ds=(a/b)\,ds_0$. Divide by counting measure on the
left rational subgroup in the norm-one group. The measure obtained this
way, `rationalFibreMeasure m ds`, equals $(a/b)$ times `m.quotient` and
its real mass equals $(a/b)$ times `m.covolume`. These measure identities
apply without a finiteness hypothesis. Real mass uses `Measure.real`,
whose value on infinite mass is zero. No finiteness result is asserted.

## Arithmetic interpretation

With $dg=dg_0$ the norm-one quotient is the coordinate convention for the
mass with the height factor removed. Under `KottwitzVolume c m`, the mass
with $ds_0$ is the arithmetic factor `Geometric.Descent.tamagawaFactor c`.
The mass for $ds$ is therefore its product with $b^{-1}$, the formula
of VII.4.1 (3). For a maximal torus with `OnoVolume` the same statement
uses `Coefficient.tauOne` for the torus action. The arithmetic equalities
are inputs. This comparison neither constructs an adelic Euler product
nor proves a Tamagawa number theorem.

Finally let $D$ be `Geometric.Descent.descendant hQ x q`, the preimage
of the connected centralizer in the quotient. Take independent product
prescriptions and `KottwitzVolume` hypotheses for $G,D$. If $u_G,u_D$
are the respective real masses at height covolumes $b_G,b_D$, then
`stableWeight` equals
\[
 \texttt{stableIndicator}\,(b_G u_G)(b_D u_D)^{-1}.
\]
This compares the numerical factors of descent. It uses the given
indicator and makes no assertion about equality of the distributions.
