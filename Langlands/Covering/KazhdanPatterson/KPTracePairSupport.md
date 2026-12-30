# Support bounds for the descended tests

`realPairDescent` allows a continuous parameter map $p:X\to\mathrm{GL}_2(\mathbb R)$ in the final block. The half-modulus uses $y^m$ and $p(x)$. The kernel is evaluated at the orbit point $t$ of $y$, the parameter $x$ and the radical element $n$.

When $y^m$ is regular semisimple, the map sending the orbit coordinate, a free final block $w$ and $n$ to $\operatorname{diag}(t^m,w)n$ is proper. This follows from properness of the powered orbit map, the Levi product coordinates and the closed embedding of Levi times radical. Suppose nonzero kernel values require $\operatorname{diag}(t^m,p(x))n$ to belong to a fixed compact set. Project its compact inverse image onto the radical and the orbit to obtain fixed compact integration domains. For a continuous kernel and locally compact first countable parameter space this gives continuity. If $p$ is proper and the space Hausdorff, projection to the free final block also gives compact support.

With $p$ the identity this constructs `realPairTest`, the compactly supported linear descent. With $p(w)=w^2$ the continuity argument applies to `realPairSquare` without any properness assumption on squaring.
