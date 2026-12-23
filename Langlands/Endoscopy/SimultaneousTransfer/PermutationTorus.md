# When the component tests disappear

The [finite set of dual tests](ComponentLifts.md) for regular inversion
in Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.4.9, pp. 91–92, depends on the enclosing torus. The
following criterion is a deduction from local duality. It concerns only
the part of the row variation detected by the enclosing torus.

## Coinvariants

`IsPermutationSummand` means that the integral module $M$ with action
$\rho$ is a retract by equivariant linear maps $j:M\to N$ and $p:N\to M$
of a module with a basis $b_i$ permuted by the group $\Gamma$. Write
$q:M\to C=M_\Gamma$ for the quotient. Define a map from $N$ to the free
abelian group on the underlying set of $C$ by

$$ b_i\longmapsto [q(p(b_i))]. $$

Permuting the basis by any group element preserves these labels, by
equivariance of $p$ and the defining relation of the quotient. Hence the
composite with $j$ induces a map on $C$. Evaluation $[c]\mapsto c$ is a
left inverse since $pj=1$. This proves `IsPermutationSummand.torsionFree`
by embedding $C$ in a free abelian group. No transitivity assumption on
the basis enters the argument.

For split tori every geometric cocharacter descends by bijectivity of
base change. Thus the Galois group fixes the chosen basis. For
$\operatorname{Res}_{E/F}\mathbb G_m$ with $E/F$ a finite extension in
characteristic zero, the
[embedding coordinates](../../GroupScheme/Torus/WeilRestrictionSeparable.md)
identify the geometric cocharacters with integral functions on the
embeddings of $E$ into an algebraic closure of $F$. Inverse pullback on
functions permutes the standard basis in the forward direction.

## The local criterion

Let $T$ be a torus over a nonarchimedean local field $F$ of characteristic
zero. By [local duality](../LocalDuality/TorusDualityProof.md),
$H^1(F,T)$ identifies with the torsion of the coinvariants of the geometric
cocharacters. The components of the fixed complex dual identify with the
characters of this finite group. If $H^1(F,T)$ is trivial, every component
has order one, so no component has nontrivial prime-power order.
Conversely, if `dualTests` is empty, the generation lemma for primary
lifts applied to the trivial subgroup shows that all components are
trivial. Finite characters separate points, proving `dualTests_empty_iff`.
In particular the tests disappear for every permutation summand as above.
This argument still leaves the matching of a first row and any kernel of
the map on first cohomology from the full twisted centralizer to $T$.
