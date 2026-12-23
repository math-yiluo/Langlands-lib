# Selecting descent classes by localization

`Langlands.Stabilization.Descent.DescentSelectionStatement` gives the
comparison in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.7.3, p. 875 and VII.7.5(1)–(4), (6)–(12), pp. 878–881.
It uses `DescentInclusion` and the convention $y\sigma(y)^{-1}$.

## Local double classes

Write $D$ for the global inclusion $I\to G$ and $E_v$ for the local
inclusions $J_v\to H_v$. Here $I$ models $I^\star(\bar F)$, $G$ models
$G(\bar F)$, and $J_v,H_v$ are their local counterparts. The index set
$W$ models all places. A `Localization` consists of a continuous
homomorphism $\rho_v:\Delta_v\to\Gamma$ of acting groups and compatible
homomorphisms $i_v:I\to J_v$, $g_v:G\to H_v$ intertwining the actions and
commuting with the inclusions. `restrictClass` sends a cocycle $z$ to
$\sigma\mapsto i_v(z(\rho_v(\sigma)))$ for `locI`, and uses $g_v$ in
place of $i_v$ for `locG`.

Let $K_v$ be any subset of the local descent set. `meets` means
$g_v(y)\in E_v(J_v)K_vH_v^{\Delta_v}$, and $S$ is the set of $y$
satisfying this at every place. Write $T$ for the classes whose
localizations at all places lie in the respective images of $K_v$
under `invClass`. The first conclusions give compatibility of `invClass`
with localization and the equivalence between `meets` and the local
class condition. Every class in $T$ is locally trivial in the ambient
group. The global image of $S$ is the intersection of $T$ with the
kernel of $H^1(\Gamma,I)\to H^1(\Gamma,G)$.

## Abelianized comparison

Take $K_v=\{1\}$ on $V$ and use the lifted hyperspecial sets of
VII.7.3 away from $V$ in the application. The global abelianization
$\alpha$ for $G$ is assumed to preserve the neutral point. A class
of $G$ with trivial abelianization and all localizations trivial is
assumed neutral, as used with the lower arrow in VII.7.5(1).
For $v\notin V$, assume injectivity of local abelianization $\beta_v$
for $J_v$ and the image formula

$$
(\beta_v\circ\mathrm{invClass}_v)(K_v)=P_v,
$$

where $P_v$ models $H^1_{ab}(\mathfrak o_v;I^\star)$. This last input
includes the surjectivity and compatibility in VII.7.5(10)–(11).

Then $T$ equals the set $C$ given by trivial localization on $V$
and membership of the abelianized localizations in $P_v$ elsewhere.
On $C$, ambient triviality is equivalent to trivial ambient
abelianization, as in (12). Thus the image of $S$ is exactly
$U$ of (2)–(4). Every choice of representatives of its double classes
maps bijectively to $U$. This calculation leaves the arithmetic
comparison inputs and centrality of the image separate.
