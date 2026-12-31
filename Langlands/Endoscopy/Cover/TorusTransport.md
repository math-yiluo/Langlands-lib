# Transport by a finite bounded pair

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§2.8, p. 40, changes gauges by a cochain of order dividing two. Construction
3.3.1, pp. 53–54, uses a common gauge for the two sets of roots. This
statement isolates transport for the resulting torus characters in the
bounded pair model, allowing any positive common degree $n$.

Assume `TorusCoverAt` with the ordinary torus correspondence and bounded
lifting. Let $x,y$ be kernel maps to $\mu_n$ representing cocycles $t,s$.
Take a bounded pair $b$ killed by $n$ with negative differential $t/s$.
The ratio is ordered from source to target for the negative differential.
In the sign case $t/s=s/t$.

`TorusTransportStatement` asserts there is a unique topological group
isomorphism $e:X\to Y$ satisfying `IsTorusTransport`. It respects the
kernel and base and on the universal lift has the formula

$$ e(v_x(u))=i_Y(\epsilon(u))v_y(u),\qquad
   \epsilon(u)=u_2(b)\in\mu_n. $$

Here $u_2$ is the circle character in the second coordinate, with its
value regarded as a complex unit. Suppose $k,k'$ are parameters for
$t,s$ and $k(w)=b_2(w)k'(w)$, where $b_2$ denotes the cochain of the
pair. For genuine characters $\chi,\psi$ with these respective finite
parameters, $\psi(e(p))=\chi(p)$ for every $p$. The base projection and
this equality already determine $e$ among all functions from $X$ to $Y$.
