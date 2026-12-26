# Proof of the connected stabilization on one adelic component

`heckeConnected` proves [HeckeConnectedStatement](HeckeConnected.md), the
form of Arthur, *The Endoscopic Classification of Representations*, §3.2,
pp. 134–135, (3.2.3) on one connected component at every radius $t\ge 0$.
Fix `HeckeProperStatement`, a `HeckeDiagram` `D` over the ordinary diagram
`A` with `D.Inputs`, a site `i`, principal data `P : D.Principal i` and,
when the site is not quasisplit, `HeckeDiagram.Comparison A i t` for every
$t\ge0$. The two conclusions are `Principal.identity` and
`Principal.stabilizes`. Both use the conclusion `D.ProperAt i t` of
`HeckeProperStatement` at $t\ge 0$.

## Evaluations on the two parts

Write $x$ for a test of the site and $c$ for an elliptic class. The
evaluation `Diagram.evaluation` is `DiscreteInduction.full` of the
transferred terms and the recursive difference `A.residual i t x`, and the
equivalence `elliptic` sends both summands to the underlying class.

- `evaluation_inl`: on a self class the evaluation is the recursive
  difference, because `full` takes the value at a class with `IsSelf`.
- `evaluation_inr`: on a proper class it is `A.transferred i c t x`.
- `Principal.mem_self`: every self class lies in `P.self`. Its `IsSelf`
  proof gives quasisplitness, so `P.self` is the singleton of the principal
  class, and the self class has the same underlying class. The two
  relevance proofs are equal by proof irrelevance, so `Subtype.ext` applies.

## The identity at a radius

`Principal.identity` proves the four fields of `Principal.Identity t`.

- `sum`: `Diagram.endoscopic_hasSum`, with `P.relevant` and `P.unit`, gives
  the weighted sum of the evaluations with value `A.endoscopic i t x`. This
  equals the ordinary trace `(A.site i).ordinary t`. At a quasisplit site
  this is `Diagram.endoscopic_quasi`. Otherwise `Comparison A i t` supplies
  a finite set `W` and the vanishing of `differenceAt` on refinements above
  `W`, which is the right side of `Diagram.endoscopic_eq_iff_above`. At
  $x$ the zero extension of a component test, the ordinary trace is the
  component trace `(D.C i).invariant t` by definition.
- `transfer`: for a self class $c$ the value is `D.residual i t f`, and the
  form is `D.residual i t g`. Matching for `P.M c` says that the orbital map
  of `P.M c` at $f$ is the stable orbital evaluation at $g$. By `P.orbital`
  that map is the stable orbital evaluation, so $f$ and $g$ have equal stable
  orbital evaluations. The `stable` field of `D.Inputs` at the quasisplit
  site gives equality. For a proper class this is the `transfer` field of
  `ProperAt`.
- `support`: the active set of `P.system` is `P.self.disjSum (D.active i S)`.
  A self class is never inactive by `Principal.mem_self`. For a proper
  class outside `D.active i S` the `vanishes` field of `ProperAt` gives zero.
- `finite`: given a matching family `g` at a level `S`, the sum over the
  disjoint union splits by `Finset.sum_disjSum`. The proper components of
  `g` form a matching family for `D.proper i`.
  - At a quasisplit site `P.self` is the singleton of the principal class
    $c_0$, with weight one by `P.unit`. As in `transfer`, the value of
    `D.residual i t` at `g` on $c_0$ is its value at $f$. The `subtract`
    field of `ProperAt` writes the component trace minus this value as the
    proper sum, which gives the equality.
  - At a nonquasisplit site `P.self` is empty. The `other` field of
    `ProperAt` with `Comparison A i t` gives the proper sum as the full
    component trace.

## The inputs of the comparison

`Principal.stabilizes` proves the four fields of `HeckeSystem.Stabilizes`
for `P.system`.

- `admissible`: on self classes lifting and the level conditions are
  `P.lifts` and `P.level`, and the inactive condition is vacuous by
  `Principal.mem_self`. On proper classes all three are the `admissible`
  field of `D.Inputs`.
- `trace` is the `trace` field of `D.Inputs`.
- `total` is the `finite` field of `Principal.identity`.
- `stable`: on a self class the form is `D.residual i t` at a quasisplit
  site, and the `quasi` field of `ProperAt` gives `StableReduction`. On a
  proper class the form is `D.lower i t c` and the `children` field applies.
