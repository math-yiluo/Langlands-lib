# Leading terms at two shifted origins

Fix a chart $C$, two rational points $v,w$ of its apartment, a rational
group element $g$, and a split chart $S$ over the algebraic closure of the
residue field. Write $H_v$ and $H_w$ for geometric torus points satisfying
`Chart.Shift` at $v$ and $w$. In particular $H_v$ has value
$\varpi^{v(\alpha)}$ on each root $\alpha$, with the powers taken in the
given tame frame.

`Chart.ReducesMotion S v w g z` (with chart argument `C`) means that there
exist these shifts, an [origin model](FacetOriginModel.md) for $C$ with
split chart $S$, and an integral section whose geometric generic point is

$$
H_w\,g\,H_v^{-1}
$$

and whose reduction in $S$ is $z$. This is an internal extension of the
single shift used for a fixer in [FacetOriginEquivariantProof](FacetOriginEquivariantProof.md).
It isolates the calculation for one pair of positions in
[NormalizerPairedMotionStatement](FacetNormalizerMotion.md). The definition
requires both shifts and the integral lift. This module proves the consequences
of such data, leaving the construction of a partner with the same reduction
as a separate problem.

## Geometric bounds and heights

`ReducesMotion.inv` inverts the section, interchanging the shifts and replacing
$z$ by $z^{-1}$. By `OriginModel.mem_integralPoints` the adjoint action of the
section preserves the depth-zero lattice at the origin. The linearity argument
`Chart.splitBound_map_of_zero` gives preservation of the geometric bound
at every rational depth there. Apply `Shift.splitBound_iff` to $H_v$ before
the action and to $H_w$ afterwards. Cancellation of $H_v^{-1} H_v$ gives
the forward implication for $g$, and using the inverse section gives the
reverse implication. This proves `ReducesMotion.bounds`. The action on Lie
vectors cannot detect central translation. `ReducesMotion.carries` adds the
height identity on rational characters from `Chart.Carries` as a hypothesis.

## Restriction and leading terms

Suppose $j:L\to C$ satisfies `Chart.Restricts` and $g=j(m)$ for a rational
point $m$ of $L$. Let $I$ denote the map on residue coordinates that keeps
the toral part and extends root coordinates by zero outside the roots of
$L$. For $X$ in the coordinate lattice at $(v,d)$, write $\ell_{v,d}(X)$
for its leading term. Assuming also that $m\cdot X$ lies in the lattice at
$(w,d)$, `ReducesMotion.adjoint_restrict` proves

$$
 S.\mathrm{expand}\big(I\ell_{w,d}(m\cdot X)\big)
 = \operatorname{Ad}(z) S.\mathrm{expand}\big(I\ell_{v,d}(X)\big).
$$

* If the residue characteristic divides the denominator of $d$, then it
  also divides the denominator of every $d-v(\alpha)$ on the retained
  roots. Indeed, $v(\alpha)$ has denominator prime to the residue
  characteristic by the shift condition. The same holds at $w$.
  Thus both leading terms vanish by `TameGrading.reduce_of_untame`.
* Otherwise, extend $X$ to the separable closure and apply the differential
  of $j$. By `Restricts.expand` the omitted coordinates are zero.
  Apply $\operatorname{Ad}(H_v)$ and scale by $\varpi^{-d}$. The toral
  coordinates are divided by $\varpi^d$ and the retained root coordinates
  by $\varpi^{d-v(\alpha)}$, by `TameFrame.power_add`.
  `OriginCoords.reduces_normalized` gives the residues of these quotients.
  This is `Shift.reduces_mapped`. Apply `OriginModel.adjoint` to the
  resulting vector. Cancellation of the source shift and naturality of
  the adjoint action under extension and the differential of $j$ identify
  the result with the vector obtained from $m\cdot X$ by shifting at $w$
  and scaling by $\varpi^{-d}$. A second application of
  `Shift.reduces_mapped` gives the formula.

For two fields with common $S,z$ the right sides agree whenever the initial
leading terms agree. Injectivity of $S.\mathrm{expand}$ and evaluation on
the retained roots prove `ReducesMotion.leading_eq_restrict`. No integral
model for the subgroup is needed. Taking the identity restriction gives
`ReducesMotion.adjoint_leading` and the comparison `ReducesMotion.leading_eq`
for the ambient charts themselves.
