# Summing a contracting distribution equation

The lemmas in `Langlands.Endoscopy.LieTrace.Cone` turn the annular decomposition for `ConeExtensionStatement` into a statement about distributions on a space of tests. They apply to a general reference measure, including zero. For a clopen set $K$, `cut` multiplies a Schwartz–Bruhat test by $1_K$. Write $R_K(f)=R(1_K f)$.

## Gluing on a compact open set

`HasDensity` means that a single $d\in L^1(\mu)$ gives $R(f)=\int d f\,d\mu$ for all tests. Boundedness of the tests makes these integrals absolutely convergent. Such distributions are closed under addition, scalar multiplication and pushforward by a homeomorphism $e$ with $e_*\mu\ll\nu$ and $\nu$ sigma-finite. The last assertion uses `integrablePushforward`.

In a locally compact totally disconnected Hausdorff space, `compact_density` deduces this representation for $R_K$ from `DensityAt` at every point of a compact clopen $K$. A local density on an open set provides a representation on each smaller clopen set by multiplying the density by its indicator. For the compactness induction, one keeps a clopen neighborhood on which all such restrictions work. Given two neighborhoods $U,B$, split each clopen $V\subset U\cup B$ into $V\cap U$ and $V\setminus U$. Addition then proves the union step. Conversely, a representation of $R_K$ gives `DensityAt` on $K$. Applying the gluing result to the compact clopen support of each test proves `zero_of_density` when the reference measure is zero.

## The series

Suppose $\mu$ is sigma-finite, $e$ is a homeomorphism with $e_*\mu\ll\mu$, $|a|<1$, and

$$R(f)=S(f)+aR(f\circ e).$$

Assume $S$ has an integrable density $d$ and $R(f\circ e^n)$ eventually stabilizes for each test $f$. In `solve` the required density is obtained by pushing the weight $a^n d(x)$ on $\mathbb N\times X$, with counting measure times $\mu$, along $(n,x)\mapsto e^n x$. The weight is integrable by the geometric series. Each iterate pulls null sets back to null sets, so the map pushes the product measure to a measure absolutely continuous with respect to $\mu$. The density supplied by `integrablePushforward` evaluates on $f$ as the limit of

$$\sum_{i=0}^{n-1}a^i S(f\circ e^i)=R(f)-a^n R(f\circ e^n).$$

The identity follows by induction. Stabilization forces the remainder to tend to zero, with no continuity assumption on the linear functional $R$.

## Passing to the annulus

In `extend`, suppose $eK\subset K$ for a compact clopen $K$, and for tests supported there assume

$$R(f\circ e^{-1})=b\big(S(f)+cR(f)\big),\qquad |bc|<1.$$

Splitting $K$ into $K\setminus eK$ and $eK$ gives the preceding equation for $R_K$ with coefficient $a=bc$ and source $R_{K\setminus eK}+b\,e_*S_K$. The source has an integrable density by gluing on the annulus and on $K$, then pushing forward the second term. If $f\circ e^n$ stabilizes on $K$ with one threshold for all its points, the cut tests stabilize as well. Thus `solve` gives the desired local density throughout $K$.
