# Naturality of reordering by continuation from the Weyl integral

`MainDiagram.reorderNaturality` proves
[`ReorderNaturalityStatement`](ReorderNaturality.md). It gives the first
square in Step 5 of AGIKMS, Theorem 6.5.1, under the stated assumptions on
matched twists, convergence and regularity. Write $R'_z$ and $R_z$ for the
reordering operators on the inductions of $\tau_z$ and $\pi_z$. The two
paths are

$$
P_z=I_B(w\Phi_z)R'_z,\qquad Q_z=R_z I_A(\Phi_z).
$$

The equivalence $w\Phi_z$ on the target Levi has the same underlying
linear map as $\Phi_z$ on the source Levi, since both target actions are
pulled back along the same Levi isomorphism. In Step 5, $w$ corresponds
to the reordering element $w_2$, and $\Phi_0$ to the given identification
on the $P_2$ row. The theorem takes the family of equivalences as input.

## The common convergence region

`Reordering.Converges.eventually_eq` proves $P_z f=Q_z f$ for every section
on the punctured neighborhood supplied by `Converges`. Fix such a $z$ and
write $R'_z=a(z)J'$ and $R_z=a(z)J$. By linearity it suffices to compare
the unnormalized operators, even if $a(z)=0$.

At $x\in G$, `Lift.Realizes` for $J'$ supplies a function $F$ on the Weyl
quotient with $F([n])=f(w^{-1}nx)$ and smooth weak integral $(J'f)(x)$.
By `SmoothWeakIntegral.HasIntegral.map`, the function $\Phi_z\circ F$ has
smooth weak integral $\Phi_z((J'f)(x))$ for $\pi_z$. On every representative
its value is

$$
\Phi_z(F([n]))=(I_A(\Phi_z)f)(w^{-1}nx).
$$

Thus `hasWeylIntegral_iff_of_formula` applied to the realization of $J$
gives $(J(I_A(\Phi_z)f))(x)$ as another integral of this same function
for the same measure. Closedness of the source Levi gives compact open
cofinality by `Plancherel.StandardIntertwining.compactCofinal`. Together
with smoothness of $\pi_z$ this gives uniqueness of the representing
vector. Equality for every $x$ gives the section identity.

## Evaluation at zero

For a section $f$ at zero, choose the extension $h$ from `Regular`. Fix
$x\in G$ and an algebraic linear functional $\ell$ on the inducing space.
The two functions $p(z)=\ell((P_z h(z))(x))$ and
$q(z)=\ell((Q_z h(z))(x))$ are meromorphic on $\mathbb C$ and continuous
at zero. Their difference vanishes on the punctured neighborhood above.

`eq_at_regular_of_meromorphic_germ` uses this vanishing to give $p-q$
infinite meromorphic order at the center of that neighborhood. Since
$\mathbb C$ is connected, `MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected`
gives infinite order at zero as well. Hence $p=q$ near zero away from zero,
and uniqueness of the limit gives $p(0)=q(0)$. The algebraic dual separates
vectors by `Module.eval_apply_injective`. Varying $x$ and using $h(0)=f$
now gives $P_0 f=Q_0 f$.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem 6.5.1, Step 5, first square on p. 117 and
its use on p. 118 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
