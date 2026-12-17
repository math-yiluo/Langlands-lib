# Specializing the orbit of a section value

`Langlands.Ngo.KostantDilation.nonpos_image` proves the regular orbit
claim for a Lie vector $x$ in the span of the nonpositive principal
grades over an algebraically closed extension $K/k$. It uses the rank
condition on the stabilizer of $x$ and smoothness of the section orbit
map. Write $U$ for its open image and $f$ for the lowering vector.

## Meeting the open image

`line` represents $x+Xy$ by a point over $K[X]$. Its specialization at
$c$ is $x+cy$ by naturality of `vectorPoints`. By
`polynomial_points_cofinite`, a line meeting $U$ at one parameter meets
it for all but finitely many parameters. First use the line $f+ax$,
whose value at zero is on the slice. Choose $a\ne 0$ giving a point in
$U$. By `smul_image`, $x+a^{-1}f$ is in $U$. Apply the same openness
argument on the line $x+cf$ to obtain `cofinite_lowering`.

## Specialization in the geometric fibre

Set $y=\epsilon(\chi(x))$. For each $g\in G(K)$ and each open
neighbourhood of $gx$ in the Lie scheme over $K$, consider the morphism
from $\operatorname{Spec}K[X]$ given by $g(x+Xf)$ together with the
projection to $\operatorname{Spec}K$. It meets the neighbourhood at zero,
so it meets it for cofinitely many $c$. Choose one of these parameters
with $x+cf$ over $U$. The nonpositive grade hypothesis lets us apply
`characteristic_line`, so this vector has characteristic $\chi(x)$.
`exists_act_section_of_mem` writes it as $g'y$ with $g'\in G(K)$. Thus
$gg'y$ lies in the given neighbourhood. This proves the closure condition
for every $g$, and `mem_sectionOrbit_of_closure` yields the result.
