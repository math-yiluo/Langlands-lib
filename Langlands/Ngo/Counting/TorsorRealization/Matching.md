# An arrow for matching geometric sections

`matching` derives a special case of arrow descent from
`TorsorDescentStatement`. For geometric sections $x,y$ of two quotient
objects with equal images and equal twists at every absolute Galois
element, there is a unique arrow carrying $x$ to $y$.

Use the finite fields of definition of $x$ and $y$ supplied by the
section descent statement. Take their compositum $E$ in the algebraic
closure. `enlarge` uses functoriality of restriction to identify the
geometric pullbacks after this enlargement. The field $E$ is finite and
hence Galois over the finite ground field $k$.

`matching_over` works with the two sections over $E$. Their images in
$X$ agree because their geometric images agree (`pull_point`) and
$\pi:\operatorname{Spec}\bar k\to\operatorname{Spec}E$ is epic.
To compare their difference cocycles, `Cocycle.toFun_eq_of_galois_eq`
reduces the comparison to the Galois graphs. Lift each automorphism of $E$
to $\bar k$ and precompose with $\pi$. By `pull_twist` these restrictions
are precisely the two geometric twists. Cancelling $\pi$ gives the required
equality on each graph.

`arrow_of_sections` now gives an arrow, and naturality carries the
conclusion to the geometric sections. For uniqueness, `section_injective`
reflects equality of the images of the chosen section along $\pi$. The
lemma `hom_ext` over the fppf cover $\operatorname{Spec}E$ then gives
equality of the arrows.
