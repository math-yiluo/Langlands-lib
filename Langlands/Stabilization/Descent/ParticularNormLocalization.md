# Localization of the maximal norm

`ParticularNormLocalizationStatement` gives a criterion for the commutation
of localization with the map of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.1.7 (1), p. 764. See VII.1.4,
p. 757 for localization and VII.1.12, pp. 772–774 for its use in summing
parameters. This is a derived criterion in `StableParameters` coordinates.
The module gives the statement only.

## Assumptions on the torus maps

Let $f:B\to C$ denote the endoscopic change from child to parent at the
global frames `D` and `A`, with alignment `h`. Let $l:B\to B_v$ and
$r:C\to C_v$ be restrictions and $g:B_v\to C_v$ the local endoscopic
change. The first part allows any local coefficient field in these
coordinate types. The hypotheses `IsRestriction` give surjectivity on
Weyl groups and trivial shifts. `IsEndoscopic` gives the identity Galois
restriction and bijective torus function for each endoscopic change.

`ParticularNorm.Agrees` requires the same Galois restriction for $l$ and
$r$, injectivity on parent torus parameters for $r$, and the following
comparison at each global quotient torus point $x$ in the parent frame.
Writing $u(x)=q_D(h.c.w(x)\,h.z)$, with $q_D$ the child conorm, it asks for
$$
 g_T(l_T(u(x))) = v\cdot r_T(x)
$$
after conversion to the given coordinate systems. Here $v$ is one fixed
member of the local parent Weyl group. In a common choice of charts it
can be the identity. Allowing $v$ records the effect of another Weyl
position. The condition involves neither stable classes nor the Weyl
component of any pair.

## Consequences

The alignment equation identifies $u$ with the inverse of $f_T$. Thus
the comparison tests the entire image of the global parameters. Local
parent Weyl elements can be distinguished on this image because the
restriction on torus parameters is injective, the restriction on Weyl
groups is onto and the action in `A.model.coords` is faithful. Using the
Weyl and Galois action equations of `Change`, the requested identities are
$$
 g_W(l_W(w)) = v\, r_W(f_W(w))v^{-1},\qquad
 d_g(\sigma) = v\, r_W(d_f(r_{\Gamma}(\sigma)))\,\sigma(v^{-1}),
$$
where $d$ denotes `shift`. The two images of each pair then differ by
this same conjugation and its Galois correction. In `Related` the
additional factor in the local centralizer can be taken to be one.
Consequently the two maps on `Stab` agree.

The second part applies this conclusion over the unchanged set of places
`V` to `E.P.norm E.i j` and `E.P.localNorm E.i j` for a single family
index. The resulting equality of `loc` with the composite using `normV`
is the commuting square of `System.Parameters.EndoscopicLocalization`
at this entry. The first part can also be applied one place at a time
outside `V`. The criterion leaves the local charts and their torus
comparison as hypotheses. It does not assert the other localization
conditions, including local fibre finiteness or transfer support.
