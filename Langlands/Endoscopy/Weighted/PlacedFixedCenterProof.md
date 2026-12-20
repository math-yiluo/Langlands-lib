# Character equations for a placed fixed centre (proof)

The theorem `placedFixedCenter` proves `PlacedFixedCenterStatement i s` for
every `DualTorusPlacement` $i$ of $E$ in $D$ and every action
$s:\Gamma\to$ `basedAutomorphisms E.datum E.base`. Write
$q:Y_D\to Y_E$ for the surjection `i.characters` and $a_\gamma$ for the
coweight equivalence of $s(\gamma)$. Put
$$
R=\langle\check\alpha_E\rangle_{\mathbf Z},\qquad
N=R+\langle y-a_\gamma^{-1}y\mid y\in Y_E,\ \gamma\in\Gamma\rangle_{\mathbf Z},
$$
so that `i.fixedEquations s` is $q^{-1}(N)$. The six conjuncts are proved
in order. This follows the fixed centre calculation of Waldspurger, §6.3
p. 170, as described on the page of `PlacedFixedCenter`.

## Lattice lemmas

The first section works with arbitrary abelian groups $X,Y$ and the
characters `TorusPoints X`.

- `mem_latticeAnnihilator_span`: a character kills the integral span of a
  set $G$ if and only if it kills $G$. The proof is induction on the span:
  sums and integer multiples of elements killed by $\chi$ are killed by
  $\chi$.
- `latticeSaturation_comap`: for $f:X\to Y$ and $A\le Y$, the saturation
  of $f^{-1}(A)$ is $f^{-1}$ of the saturation of $A$, since
  $f(n x)=n f(x)$.
- `range_eq_latticeAnnihilator_ker`: if $r:X\to Y$ is surjective, then a
  homomorphism $e$ given by precomposition with $r$ has image the
  annihilator of $\ker r$. A character that kills $\ker r$ factors through
  $r$ by `AddMonoidHom.liftOfSurjective`.

## The centres as annihilators

- `dualCentre_eq_latticeAnnihilator`: `dualCentre E` kills every coroot,
  so by `mem_latticeAnnihilator_span` it is the annihilator of $R$.
- `dualAction_eq_self_iff`: a point $\kappa$ is fixed by `dualAction E a`
  exactly when $\kappa(y-a^{-1}y)=1$ for all $y$. This holds because
  `dualAction E a κ` evaluates $\kappa$ at $a y$ (`dualAction_apply`).
- `pinnedFixedCentre_eq_latticeAnnihilator`: `LocalDuality.pinnedFixedCentre E s`
  consists of the points of the dual centre that are fixed by every
  $s(\gamma)$. By the two previous lemmas it is the annihilator of $N$.
  Here $N$ is rewritten as the span of the union of the action differences
  and the coroots (`Submodule.span_union`).

## The integral kernel of the rational projection

In the namespace `FixedCenterCharacters`, `project_eq_zero_iff` shows that
for any action $t:\Gamma\to$ `E.datum.Aut` the kernel of `project E t` is
the saturation of the integral relations $N_t$. These relations are
spanned by the coroots and the differences $y-t(\gamma)^{-1}y$ with
$y\in Y_E$.

- The private submodule `denominators` consists of the rational vectors
  $z\in Y_{E,\mathbf Q}$ with $n z$ equal to the image of an element of
  $N_t$ for some $n>0$. It is a $\mathbf Q$-subspace: a sum uses the
  product of the denominators, and a scalar $c$ uses `c.den`
  (`Rat.den_mul_eq_num`).
- `relations_le` shows that `relations E t` lies in `denominators`. For a
  rational action difference $y-a^{-1}y$ the proof is induction on the
  tensor $y\in\mathbf Q\otimes Y_E$. On a pure tensor $c\otimes x$ the
  difference is $c\cdot(1\otimes(x-a^{-1}x))$. The rationalized coroots
  lie in `denominators` with $n=1$.
- `integralRelations_le_ker` shows that $N_t$ lies in the kernel of
  `project E t`, since its generators map to the generators of
  `relations E t`.
- `project_eq_zero_iff` combines the two. If `project E t y = 0`, then the
  rationalization of $y$ lies in `relations E t`. So $n y$ and some $m\in N_t$
  have the same image in $\mathbf Q\otimes Y_E$. Rationalization is injective
  because $Y_E$ is free (`Module.Flat.tensorProduct_mk_injective`), so
  $n y=m\in N_t$. Conversely, if $n y\in N_t$ then $n$ times the projection
  of $y$ is zero. The target is a rational vector space, so the projection
  of $y$ is zero.

## Assembly

Let $t$ be the composite of $s$ with the inclusion of the based
automorphisms. This is the action used by `fixedRestriction` and
`fixedEvaluation`.

1. `i.center` is the image of `dualCentre E` under `dualProjection q`. By
   `dualCentre_eq_latticeAnnihilator` and `map_latticeAnnihilator` (in the
   module `RealDualTorusProof`), it is the annihilator of $q^{-1}(R)$.
2. In the same way, `pinnedFixedCentre_eq_latticeAnnihilator` and
   `map_latticeAnnihilator` give `i.fixedCenter s` as the annihilator of
   $q^{-1}(N)$.
3. By `latticeSaturation_comap`, the saturation of $q^{-1}(N)$ is the
   inverse image of the saturation of $N=N_t$. By `project_eq_zero_iff` this
   is the kernel of `fixedRestriction`, the composite of $q$ with the
   corestriction of `project E t` to its range.
4. `fixedRestriction` is surjective as the composite of $q$ with a
   corestriction to the range (`LinearMap.surjective_rangeRestrict`).
5. `fixedEvaluation` is precomposition with a surjection and is therefore
   injective.
6. Rewrite `i.fixedCenter s` by step 2. By `dualNeutral_latticeAnnihilator`
   (in the module `DualNeutralAnnihilatorProof`) its identity component is
   the annihilator of the saturation of $q^{-1}(N)$. By step 3 this is the
   annihilator of the kernel of `fixedRestriction`. That annihilator is the
   range of `fixedEvaluation` by `range_eq_latticeAnnihilator_ker`.

The theorem uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
