# Global scalar maps and the identity case of the unipotent comparison

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
III.6.1 (1), p. 376, use the identity on the cocharacter space of a
single group. The end of VI.5.6, p. 699, singles out this case. The
lemma in VI.5.7, p. 700, concerns rescaling the global map. The derived
`NonstandardScalarIdentityStatement` connects these two steps for the
same pin and chamber on both sides over a number field.

For a rational number $q$, one has $q j_* = 1$ precisely when the
matching $\tau$ fixes every signed root and $q b(i)=1$ for every $i$.
In the presence of a root this forces $q>0$. For every set of good places
$V$ in the sense of VI.5.6, $q$ is then a unit outside $V$. The sign
conclusion uses the fixed chambers. The equivalence in VI.5.6 allows
changes of coordinates as well. When there are no roots, the criterion
still applies and imposes no restriction on $q$.

When $j_*=1$, consider any place with the same local pin on the two
sides. If the two ambient group isomorphisms of a specialization agree,
the induced map on geometric toral Lie points is the identity. There is
no separate hypothesis on the equality of the torus isomorphisms.

`SelfComparison` uses one ordinary coefficient, one chart and equal
ambient Haar measures. Its specializations identify both groups by the
chart's isomorphism. The measured rows of `Comparison`, the local
transfer and common parameter conditions, the chart's germ conditions
and finiteness of the first stable slices are inputs. The following
cases give `Presentation.Conclusion`.

* If $j_*=1$, these inputs suffice for any finite set of places.
* Suppose $V$ is good and $q j_*=1$. Assume the same regular centralizer
  and orbit dimensions $k,m$ throughout $V$. For each normalized
  rescaling with multiplier $q\ne 1$, assume `Geometric` as in
  `NonstandardNormalization`. This includes stability below the relevant
  inner data, transfer at $q^{-1}$, the expansion and paired chart
  extensions. Only this case of the geometric scaling argument is used.

The conclusion includes correspondence of the stable unipotent tensors,
uniqueness of the local identifications and of the two realizing tensors,
transport, finiteness of slices on both sides and equality on matching
tests and their germ pairs. This treats a common presentation. Comparing
unrelated choices of charts for isomorphic groups requires additional
compatibility results.
