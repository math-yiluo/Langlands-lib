# Proof of the standard base change datum for the unitary torus

The theorem `unitaryOneDatum` proves
[`UnitaryOneDatumStatement`](UnitaryOneDatum.md). Write
$P=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ for
`Doubling.swap 1`, $S$ for the interchange `Doubling.swap 2` of the two
two-dimensional summands of $\mathbb C^4$, and
$d(g)=\operatorname{diag}(g,\theta(g))$ for `Doubling.graph θ g`.

## Construction for an open subgroup of index two

The namespace `UnitaryOne` works with an arbitrary topological group $W$
and an open subgroup $U$ of index two. Specializing to
$W=\Gamma_F$ and $U=W_E$ gives the datum of the statement.

**The twist.** `tinv n` is the inverse transpose $g\mapsto{}^tg^{-1}$ of
$GL_n(\mathbb C)$ as a continuous homomorphism. It is involutive, commutes
with the block embedding `Doubling.pair`, fixes `Doubling.swap n` and sends
the scalar $x$ to $x^{-1}$. The automorphism `twist` is
$\theta(g)=P\,{}^tg^{-1}P$. Multiplicativity and $\theta^2=1$ follow from
$P^2=1$ and the properties of `tinv`, and continuity from that of `tinv`.
The lemma `twist_unitaryPair` computes
$\theta(\operatorname{diag}(x,y))=\operatorname{diag}(y^{-1},x^{-1})$:
the inverse transpose inverts the two entries and conjugation by $P$
exchanges them (`Doubling.swap_conj`). The lemma `twist_swap` gives
$\theta(P)=P$. Finally, `eq_twist` shows that every automorphism with the
matrix formula of `IsUnitaryOne` agrees with `twist` at every point.

**The permutation lift.** `liftHom U hU` sends $w$ to $1$ on $U$ and to
$P$ off $U$. It is a homomorphism by `Subgroup.mul_mem_iff_of_index_two`
and $P^2=1$, the argument used for `SL2EllipticTorus.weylHom`. It is
continuous because an open subgroup is clopen. Since $\theta$ fixes $1$
and $P$, it fixes every lift (`twist_liftHom`).

**The base extension.** `torusHom` is
$(x,y)\mapsto\operatorname{diag}(x,y)$, whose values are `unitaryPair x y`.
The subgroup `base U hU` consists of the pairs $(g,w)$ for which
$g\,p(w)^{-1}$ lies in the range of `torusHom`. It is a subgroup because
conjugation by $p(w)$ maps the diagonal torus to itself, and `mem_base`
rewrites membership as $g=\operatorname{diag}(x,y)\,p(w)$. The fibre over
$1$ is the range of `torusHom`. This range is connected because
$\mathbb C^\times$ is path connected. The base is stable under $\theta$
because $\theta(\operatorname{diag}(x,y)p(w))=\operatorname{diag}(y^{-1},x^{-1})p(w)$.
Injectivity of `unitaryPair` then gives `base_fixed_iff`: an element
$(g,w)$ of the base has $\theta(g)=g$ exactly when
$g=\operatorname{diag}(x,x^{-1})\,p(w)$ for some $x$.

**The endoscopic extension.** `doubled` is `Doubling.double` applied to
this base and $\theta$. By `Doubling.graph_conj` and
`Doubling.graph_injective`, $d(y)$ commutes with $S$ if and only if
$\theta(y)=y$ (`graph_comm_iff`). The subgroup `group` is the doubled
extension intersected with the centralizer of $(S,1)$. Hence `mem_group_iff`
describes its elements as the pairs $(d(x),w)$ with $(x,w)$ in the base
and $\theta(x)=x$. This is the `fixed` clause of `SimpleTwist`.

**The datum.** `datum` has $\tilde s=S$, the twist of the doubled group,
and the trivial cocycle.

- *Closedness.* Inside the doubled extension, membership is the equation
  $x_1S=Sx_1$ between two continuous maps to the Hausdorff group
  $GL_4(\mathbb C)$.
- *$\tilde s$ and semisimplicity.* $\tilde s$ times the inverse of the
  twist is $1$. Since $S^2=1$, the squarefree polynomial $X^2-1$
  annihilates $S$ (`isSemisimple_of_mul_self`, as in
  `SL2EllipticTorus.isSemisimple_sElt`).
- *The dual group.* Both sides of `dual_eq` are compared with the set
  of elements of the doubled dual group that commute with $S$. The
  left-hand side equals this set. By `dual_comm_eq`, the set is the image
  of $\mathbb C^\times$ under $x\mapsto d(\operatorname{diag}(x,x^{-1}))$.
  This image is connected and contains $1$, so it is its own connected
  component of $1$.
- *Section.* $w\mapsto(d(p(w)),w)$ is a continuous homomorphism. Its
  values lie in `group` because $(p(w),w)$ lies in the base and
  $\theta(p(w))=p(w)$.
- *Cocycle.* The constant cocycle $1$ uses
  `SL2EllipticTorus.isCocycle_one` and
  `SL2EllipticTorus.cohomologous_one`. The conjugation condition holds
  because every element of `group` commutes with $(S,1)$.

`simpleTwist U hU hopen` assembles these data. The fields `element` and
`trivial` hold by definition.

## The theorem

Let $E/F$ be a quadratic extension of number fields inside $\bar F$. Since
$F$ has characteristic zero, $\bar F/F$ is Galois
(`IsAlgClosure.isGalois`). $E$ is finite dimensional over $F$, so
`IntermediateField.finrank_eq_fixingSubgroup_index` shows that
$W_E$ has index two and `IntermediateField.fixingSubgroup_isOpen` that it
is open. By definition, `liftHom` at the fixing subgroup is
`unitaryLift E`.

*Existence.* The datum `simpleTwist` at the fixing subgroup satisfies
`IsUnitaryOne`. Its base clause is `mem_base`, and its matrix formula
for $\theta$ holds by definition.

*Uniqueness of the formulas.* Let `R` satisfy `IsUnitaryOne E R`. By
`eq_twist`, `R.θ` agrees with `twist` at every point. This gives the
formulas for $\theta$ on `unitaryPair x y` and on the lifts. For the
endoscopic extension, `R.fixed` reduces membership in `R.D.group` to
fixed points of $\theta$ in `R.base`. The base clause of `IsUnitaryOne`
and `base_fixed_iff` identify these fixed points as the elements
$\operatorname{diag}(x,x^{-1})\,p(\sigma)$.
