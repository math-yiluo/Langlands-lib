# The dual centres for the quadratic torus in SL₂: proof

The module `Langlands.Stabilization.Coefficient.SL2CentresProof` proves
[`SL2CentresStatement`](SL2Centres.md) as the theorem
`Langlands.Stabilization.Coefficient.sl2Centres`. Its auxiliary results live in the
namespace `Langlands.Stabilization.Coefficient.SL2Centres`. The proof uses only the matrices
of [SL2EllipticTorus](../../Endoscopy/Data/SL2EllipticTorus.md): the torus
$t(u)=\operatorname{diag}(u,1,u^{-1})$, the Weyl element $n$, the unipotent elements
`upper a` and $s=t(-1)$. It also uses the facts proved there: $n\,t(u)\,n^{-1}=t(u^{-1})$,
and `centralizer_sElt`, by which an element of the dual group commuting with $s$ is $t(u)$ or
$t(u)n$.

Throughout, $W_E\subset W$ is a subgroup of index two, open in the topological group $W$, and
the datum is `SL2EllipticTorus.datum` for this subgroup. Its group is the set of pairs
$(g,\sigma)$ with $g\in T\cdot n_\sigma$, where $n_\sigma=1$ for $\sigma\in W_E$ and
$n_\sigma=n$ otherwise.

## The torus

The map $u\mapsto t(u)$ is injective: the upper left entry of $t(u)$ is $u$. The torus is
commutative. Conjugation by $t(r)n$ sends $t(s)$ to $t(s^{-1})$, so
`torus_weyl_not_inner` holds: for $s=2$ this differs from conjugation by any $t(r)$. A unit
with $u^{-1}=u$ is $\pm1$.

## The ambient centre is trivial

`eq_one_of_mem_center`: an element $g$ of the centre of the adjoint model of
$\mathrm{PGL}_2(\mathbb C)$ commutes with $s$. By `centralizer_sElt` it is $t(u)$ or $t(u)n$.

- If $g=t(u)$, compare the $(0,1)$ entries of `upper 1 * t(u)` and `t(u) * upper 1`. They are
  $-2$ and $-2u$, so $u=1$.
- If $g=t(u)n$, then $g$ commutes with every $t(s)$. This contradicts
  `torus_weyl_not_inner`.

Hence `center_lgroup`: the centre is the trivial subgroup.

## The endoscopic dual group and its centres

- `datum_dual`: the fibre of the datum's group over $1$ is the torus $T$, since $n_1=1$.
- `datum_centreH`: the centre of the endoscopic dual group is $T$, because $T$ is commutative.
- `eq_one_or_sElt_of_commute`: let $t(u)$ commute with the whole endoscopic L-group. Choose
  $\sigma\notin W_E$; the index is two, so $W_E\ne W$ (`exists_not_mem`). The pair $(n,\sigma)$
  lies in the group. Commuting with it gives $t(u)n=n\,t(u)$, hence $t(u^{-1})=t(u)$ and
  $u=\pm1$.
- `sElt_comm`: conversely, $(s,1)$ commutes with the group. This follows from `sElt_conj`.
- `mem_datum_fixedH`: together, the fixed endoscopic centre is exactly $\{1,s\}$.

## Ellipticity

`eq_one_of_mem_connectedComponentIn`: let $S\subseteq\{1,s\}$. The real part of the upper left
entry is continuous. It is positive at $1$ and negative at $s$. The two sets where it is
positive and where it is negative are open and disjoint, and they cover $S$. The connected
component of $1$ in $S$ is preconnected and contains $1$, so it lies in the positive part.
Therefore it is $\{1\}$, which lies in the endoscopic centre. This is `datum_isElliptic`.

## The kernel of the outer action

`datum_outKernel` shows that the kernel equals the endoscopic dual group. One inclusion is
`EndoscopicDatum.dual_le_outKernel`. For the other, let $x$ be in the kernel. Then $x$ fixes
$s$ up to the ambient centre, which is trivial, so $x$ commutes with $s$. By
`centralizer_sElt`, $x$ is $t(u)$ or $t(u)n$. In the second case, conjugation by $x$ on $T$
is inversion. But membership in the kernel makes it agree with conjugation by an element of
$T$, which `torus_weyl_not_inner` rules out. So $x\in T$.

## Character coordinates

- `signRep`: the sign representation of $W$ on $\mathbb Z$. It is $+1$ on $W_E$ and $-1$
  elsewhere; it is multiplicative by `Subgroup.mul_mem_iff_of_index_two`. Its kernel is $W_E$
  (`signRep_ker`).
- `coord`: the coordinate of $z$ in the endoscopic centre is the $u$ with $t(u)=z$. It is
  multiplicative. Its value is the upper left entry of $z$ (`coord_val`), and its inverse is
  the lower right entry. Hence it is continuous.
- `torusEval`: the multiplicative equivalence from the endoscopic centre to
  $\operatorname{Hom}(\mathbb Z,\mathbb C^\times)$ sending $z$ to $m\mapsto\mathrm{coord}(z)^m$.
  The inverse sends $f$ to $t(f(1))$.
- `isInducing_torusEval`: the map $z\mapsto(m\mapsto\mathrm{coord}(z)^m)$ into
  $(\mathbb C^\times)^{\mathbb Z}$ is continuous. The continuous map $f\mapsto t(f(1))$ is a
  left inverse, so the map is an embedding.
- `torus_action` and `torusEval_action`: an element $(g,\sigma)$ of the endoscopic L-group
  acts on $T$ trivially for $\sigma\in W_E$ and by inversion otherwise. This matches the sign
  action on the character lattice: take $y=z$ or $y=z^{-1}$.

## The global realization

`globalData` takes:

- the projection to be the identity of the absolute Galois group, with trivial cocycle and
  the identity twist;
- the ambient model `ambientModel` with module the trivial group `Unit`, the trivial action and
  constant evaluation. This is an isomorphism because both sides are trivial;
- the endoscopic model `torusModel` with module $\mathbb Z$, the sign representation and
  evaluation `torusEval`. The representation is smooth because its kernel is the open
  subgroup $W_E$;
- the identity maps for the pullback and for $\theta$. Then the descent condition holds by
  definition, and semisimplicity holds because $\theta-1=0$.

Finally, `sl2Centres` works with an intermediate field $E$ of degree two. It is finite
dimensional, $[\Gamma:\Gamma_E]=2$ by `IntermediateField.finrank_eq_fixingSubgroup_index`, and
$\Gamma_E$ is open by `IntermediateField.fixingSubgroup_isOpen`. The required coordinates
follow from the construction:

- the ambient module is the subsingleton `Unit`;
- the kernel of the action is $\Gamma_E$;
- the generator is $1\in\mathbb Z$, whose evaluation at $z$ is $\mathrm{coord}(z)$, the upper
  left entry;
- the action of $\sigma\notin\Gamma_E$ is negation.

The remaining three conclusions are `center_lgroup`, `mem_datum_fixedH` and `datum_outKernel`.

## Sources

The mathematics follows the sources cited for the statement in [SL2Centres](SL2Centres.md):

- Labesse and Langlands, *L-indistinguishability for SL(2)*, §5
  (`labesse-langlands-1979-l-indistinguishability-sl2`). They identify the endoscopic group as
  the torus and the Galois action on its characters.
- Kottwitz, *Stable trace formula: elliptic singular terms*, §9.4
  (`kottwitz-1986-elliptic-singular-terms`). It treats the central and outer factors.

The computations of the centres, of the fixed centre and of the kernel of the outer action are
direct matrix computations specific to this model.
