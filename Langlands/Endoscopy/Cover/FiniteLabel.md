# Finite covers from a common Borel pair

In Kaletha, arXiv:2209.14357v2, §3.2, p. 52, the character on the
endoscopic side is a product of a sign and a character killed by $n$,
so one needs the cover of degree $\operatorname{lcm}(n,2)$ as well as the
double cover. `FiniteLabelStatement` applies the rational-point construction
of §2.3 (Constructions 2.3.1 and 2.3.3, Fact 2.3.5 and Remark 2.3.6,
pp. 21–23) simultaneously to all positive degrees. This is a derived
statement about covers once the labels have been given.

Let $F$ be a locally compact second countable Hausdorff field with
continuous ring operations, $K$ a separable closure, and $G$ connected
reductive over $F$. Assume the maximal torus $T$ in the choice of torus
and derived cover lies in a rational Borel. Then $G$ is quasi-split.
For every topological group $W$ over $\operatorname{Gal}(K/F)$ take
ordinary torus inputs for $T$ and $T_{\rm sc}$ satisfying naturality
for $T_{\rm sc}\to T$. `FiniteLabelAt` supplies an admissible presentation
of $G(F)$ and a torus splitting. The resulting central extension and
both lifts are common to `HasLabelCovers` and `HasFiniteLabels`.

For $n>0$ and a full hypercocycle pair $p$ with $p^n=1$, the latter
predicate takes the pushout by evaluation at $p$. Its total group is
locally compact and Hausdorff, and the row is topologically exact,
central, with covering projection and continuous lift of the map from
$G_{\rm sc}(F)$. The restriction to $T(F)$ uses evaluation at the
first component of $p$. A unique continuous homomorphism realizes
the Cartesian square with the prescribed values on the original torus
extension. For a second pair killed by the same $n$ in the same
`hyperClass`, a unique continuous isomorphism fixes the kernel and
base and preserves the two lifts. This comparison keeps the degree
fixed even when the order of the label is smaller.
