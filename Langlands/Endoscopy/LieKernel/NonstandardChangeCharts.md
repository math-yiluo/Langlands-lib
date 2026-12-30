# The roots of a regular chart are the roots of the pinned torus

The module `Langlands.Endoscopy.LieKernel.NonstandardChangeCharts` turns the eigenvector
comparisons of [`NonstandardChangeRoots`](NonstandardChangeRoots.md) into a bijection of
root sets. It works for a regular chart `LieTrace.RegularChart` of a rational element $z$
of a pinned group $D$, and a geometric point $g$ carrying $z$ to a regular toral point
$X$.

## Charts

- `targetMap_mem_weightSpace_zero`, `targetMap_lie_targetMap`: the tangents of a
  commutative group have weight zero under the group's own adjoint action. Hence they
  commute.
- `chart_point_eq`, `chart_mem_centralizer`: the rational tangents of a regular chart of
  $z$ centralize $z$.
- `chart_surjective`: every rational centralizer direction of $z$ is a chart tangent. The
  chart represents the centralizer of $z$, so its Lie algebra is the image of the chart
  (`SubgroupFunctor.lie_eq_range`). A vector commuting with $z$ lies in that Lie algebra
  (`Lie.mem_elementCentralizerLie_of_lie_eq_zero`).
- `chartValue_galois`, `chartValue_neg`, `chartValue_zero`: chart values satisfy
  $d(\sigma\alpha)(v)=\sigma(d\alpha(v))$ for rational $v$
  (`Weighted.LocalExp.tangentValue_galois`), are additive in the character, and vanish at
  the trivial character.

## The root bijection

`exists_root_equiv`: let $G$ be connected reductive and $T_K$ split. Let $U_v$ be the
pinned toral points of the chart tangents $v$ for $g$. Then there is a bijection
$\Phi$ from the finite root set `rootFinset K C.i` of the chart onto the pinned root index
with
$$
d\alpha(v)=U_v\bigl(\alpha_{\Phi(\alpha)}\bigr)\qquad\text{for all rational tangents } v.
$$
A chart root gives a pinned weight $\chi$ by `chart_to_pinned`. If $\chi=0$, all chart
values of $\alpha$ vanish and `chartValue_ext` gives $\alpha=0$. So $\chi$ is a root of
the pinned torus, hence a root of the pinned root datum (`IsRootDatumOf`). Conversely
`pinned_to_chart` gives a weight $\alpha$ of $T_K$ for each pinned root $\alpha_j$. It is
nonzero because its value at the chart point is $X(\alpha_j)\neq0$, $X$ being regular.
The two maps are inverse to each other by `chartValue_ext` on the chart side, and by
`pinned_ext` and injectivity of the roots on the pinned side.

## Positive proportionality

- `root_eq_of_zsmul`: in a reduced integral root pairing, $m\alpha_a=n\alpha_c$ with
  $m,n>0$ forces $a=c$. The multiples are linearly dependent, so
  $\alpha_a=\pm\alpha_c$. The minus sign would give $(m+n)\alpha_c=0$.
- `eq_of_pos_smul_chartValue`: two chart roots whose chart values are proportional by
  positive rationals at every rational tangent are equal. Through $\Phi$ the integral
  multiples of the two pinned roots have the same coordinates, so they are equal by
  `pinned_ext`. Reducedness of the pinned datum (`BasedDatum.reduced`) then applies.

The positivity of the scales of a nonstandard triple and the reducedness of root systems
are as in J.-L. Waldspurger, *L'endoscopie tordue n'est pas si tordue* (2006 manuscript),
§1.7, pp. 13–14.
