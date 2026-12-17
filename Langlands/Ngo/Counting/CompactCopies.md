# Compact trace on a finite disjoint union of copies

The trace comparison for disjoint copies follows from restriction to the clopen subschemes and cyclicity of trace.

`compactTrace_copies` is the additivity calculation needed for the geometric
translation count. Let $X,Y$ be separated schemes of finite type over a
separably closed field of prime characteristic different from $\ell$. Let
$j_t:X\to Y$ be open and closed immersions indexed by a finite set $I$,
with disjoint images covering $Y$. For proper endomorphisms $f$ of $X$ and
$g$ of $Y$ satisfying $g\circ j_t=j_t\circ f$, the result is
$$
 \operatorname{compactTrace}_\ell(g)
 = |I|\operatorname{compactTrace}_\ell(f).
$$

The splitting comes from the clopen idempotents in
`WeilConjectures.TraceFormula.LocalTerm`. For each immersion the adjunction
unit $A\to j_{t*}j_t^*A$ has a right inverse, and the resulting projector
on $A$ is the clopen idempotent. `unit_section` obtains these identities
from the clopen counit and section by cancelling a comparison isomorphism.
`sum_clopenIdempotent_app` says that the projectors sum to the identity.
Apply this to the tensor unit and push forward with compact support to
the point. `transfer_sections` transports the identities through an
additive functor and the isomorphisms on the targets. In `compact_sections`
these identify the resulting restrictions with `compactUnitMap`, using
properness of $j_t$, composition of pushforwards with compact support and
the monoidal unit comparison for pullback.

After taking cohomology in degree $i$ the restriction maps $r_t$ and their
sections $s_t$ satisfy $r_t s_t=1$ and $\sum_t s_t r_t=1$. Write $a=g^*$
and $b=f^*$ in this degree. `geometricCompact` supplies finite
dimensionality and the functoriality giving $r_t a=b r_t$. Hence
$$
 \operatorname{tr}(a)=\sum_t\operatorname{tr}(s_t r_t a)
 =\sum_t\operatorname{tr}(r_t a s_t)=\sum_t\operatorname{tr}(b).
$$
`trace_copies` proves this linear algebra calculation. Multiplication by
$|I|$ commutes with the alternating `finsum`, giving the claimed equality.
