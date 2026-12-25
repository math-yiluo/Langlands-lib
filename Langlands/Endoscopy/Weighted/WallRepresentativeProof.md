# Borel representatives and conjugation of the radical coordinate

`wallRepresentative` proves
[WallRepresentativeStatement](WallRepresentative.md). It is the pair of
`quotientBorelSection`, which proves `QuotientBorelSectionStatement`, and
`conjugateWall`, which proves `ConjugateWallStatement`.

## Borel representatives

Let $A$ be a closed subgroup of a second countable, locally compact Hausdorff
group $M$. The proof does not use the dense-sequence construction described in
the statement page. The left quotient $A\backslash M$ is Hausdorff by
`leftQuotient_t2Space`, and the coset map $M\to A\backslash M$ is continuous
and surjective by `leftQuotient_isOpenQuotientMap`. A locally compact second
countable space is σ-compact. So
`Langlands.Global.WeilSiegel.exists_measurable_orbit_section` applies to the
coset map and gives a Borel map $r:A\backslash M\to M$ with $Ar(x)=x$ on the
image of the coset map. That image is the whole quotient, so $r$ is a right
inverse of the coset map.

## Two lemmas on the parabolic chart

Let $i$ and $j$ be the Levi embedding and the embedding of the twisted Levi
space in a `ParabolicChart`. For $y$ in the twisted Levi space the commutator
coordinate $c_y$ on the radical $U$ is defined by
$u^{-1}j(y)u=j(y)c_y(u)$, the identity `ParabolicChart.conj_U`. Write
$a=i(m)$.

`ParabolicChart.commutator_levi_conj` shows: if $aua^{-1}\in U$, then
$$
 a\,c_{m^{-1}pm}(u)\,a^{-1}=c_p(aua^{-1}).
$$
The proof writes $au=(aua^{-1})a$. It evaluates the conjugate
$(au)^{-1}j(p)(au)$ in two ways. Conjugating first by $a$ uses
`ParabolicChart.conj_i`, $a^{-1}j(p)a=j(m^{-1}pm)$, and then `conj_U` at
$m^{-1}pm$. Conjugating first by $aua^{-1}$ uses `conj_U` at $p$ and then
conjugation by $a$. The axioms `TwistedSpace.commute` and
`TwistedSpace.right_mul` collect the two answers as right translates of one
point of the twisted space. By injectivity of the right action at that point
(`right_bijective`), $c_p(aua^{-1})\,a=a\,c_{m^{-1}pm}(u)$.

`ParabolicChart.quasiMeasurePreserving_levi_conj` shows that if every $i(m)$
normalizes $U$, then $u\mapsto aua^{-1}$ is quasi measure preserving for the
radical Haar measure $du$. The radical is closed in a second countable, locally
compact Hausdorff group, so it is itself second countable and locally compact.
Conjugation by $a$, with inverse conjugation by $i(m^{-1})$, is a topological
group automorphism of $U$. So the pushforward of $du$ is again a Haar measure
(`ContinuousMulEquiv.isHaarMeasure_map`). Two Haar measures are mutually
absolutely continuous (`Measure.absolutelyContinuous_isHaarMeasure`).

## The wall coordinates

In `conjugateWall`, let $r$ be the Borel section of the first part. For a
coset $x$ put $m=r(x)$ and $a=i(m)$, and define
$$
 z_x(u)=π(aua^{-1}),\qquad τ_x=ξ(m)\,ρ(i(m^{-1})).
$$
Here $τ_x$ is a linear automorphism of $F^κ$ with inverse
$ξ(m^{-1})\,ρ(i(m))$, since $ξ$ and $ρ\circ i$ are multiplicative. The
measure $η$ is the given one. The required properties hold for every coset,
not only almost everywhere:

- $(x,u)\mapsto z_x(u)$ is measurable. It is the composite of the measurable
  map $π$, the continuous map $(m,u)\mapsto i(m)ui(m)^{-1}$ and the
  measurable map $r\times\mathrm{id}$.
- $x\mapsto τ_x(w)$ is measurable for each $w$. The map
  $m\mapsto ξ(m)ρ(i(m^{-1}))w$ is continuous by the continuity of $ξ$, of
  inversion and of the Levi orbits of vectors under $ρ$, and $r$ is
  measurable.
- Each $z_x$ is quasi measure preserving from $du$ to the product of copies of
  $η$. It is the composite of $π$ with the conjugation of the previous
  section.
- Consider the change of variables in `ParabolicMeasures.change`, at a point
  $b$ where the base commutator identity holds. Its radical coordinate at
  $(x,u,k)$ is $c_{y}(u)$, where $y$ is the orbit point
  `cosetOrbit C (N.p b) (N.hl b) x`. Since $x$ is the coset of $m$, the
  orbit point is $y=m^{-1}p(b)m$. By `commutator_levi_conj`,
  $$
   z_x(c_y(u))=π\bigl(c_{p(b)}(aua^{-1})\bigr)=Δ_{χ(b)-1}\bigl(z_x(u)\bigr).
  $$
- The eigenvector identity gives $τ_x f(z_x(u))=f(π(u))$, so
  $h(u)=\|f(π(u))\|^s=\|τ_x f(z_x(u))\|^s$. In detail,
  $f(z_x(u))=ρ(au^{-1}a^{-1})v$ and $i(m^{-1})\,au^{-1}a^{-1}=u^{-1}i(m^{-1})$.
  So
  $$
   τ_x f(z_x(u))=ξ(m)\,ρ(u^{-1})\,ρ(i(m^{-1}))v=ξ(m)ξ(m^{-1})\,ρ(u^{-1})v
   =f(π(u)).
  $$

These are the conditions of `ParabolicMotion.WallCoordinates`.

## Sources

The construction follows the change of Levi representative for the rank-one
weights in Arthur, *The local behaviour of weighted orbital integrals*, §3,
(3.2)–(3.4), pp. 237–238, and Lemma 3.1, pp. 239–240. It applies to the Levi
orbit measure of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5, pp. 194–195.
