# Pullback from the connected centralizer

MW VII.5.8, p. 828, uses the stable covering formula of VII.4.6
(pp. 809–811) on the descended test before comparing the component
groups. Page 830 identifies the split covolumes, and VII.5.9, pp. 830–831,
uses the nonstandard comparison of VI.5.6 (pp. 698–699). The following
is the covering step in coordinates with the ordinary Tamagawa numbers
of `CentralizerDescent`.

Write \(H\) for the connected centralizer in the given model,
\(v\ne0\) for the common split covolume and \(H_{\rm sc}\) for the
simply connected cover of its derived group. `Model` presents the two
identity parameters as a pair in a `CoveringStable.Family` with realized
levels. Its modified Tamagawa numbers are \(\tau(H)/v\) and \(1\).
These identifications, including the value on the simply connected
group, are inputs. The upstairs marking has rational and endoscopic
localization data and an identity fibre as in `CoveringSpecialization`.

For the given stable test \(f\), `Matches` asks for a stable test \(y\)
with the descent rows of \(f\) near the identity. The pullback of its
ordinary lift has the same stable class as a raw test \(\phi\) whose
exponential germ is that of
\[
  \left(\prod_{a\in V}dh_a(K_a)\right)\psi .
\]
Here \(\psi\) is the second test in the nonstandard row and \(K_a\)
is the reference compact of its second chart. This choice accounts for
the measure coordinates in `NonstandardExponential`.

Assume the stated covering comparisons and their inputs, geometric
support of the downstairs stable unipotent form on the descent filter,
and stability of the upstairs class coefficient. Then the marked
parameter coefficient upstairs is the class coefficient at the identity,
and
\[
 \tau(H)^{-1} S^H(SA_{\rm unip},\operatorname{desc} f)
       = v^{-1} r_2 ,
\]
where \(r_2\) is `r.second`, the Haar-normalized evaluation on \(\psi\).
This is the scalar hypothesis of `DescentScalar` for the actual
centralizer data. It concerns the connected group only. It neither
chooses a power of the component order nor constructs the auxiliary
central extension of VII.5.8.
