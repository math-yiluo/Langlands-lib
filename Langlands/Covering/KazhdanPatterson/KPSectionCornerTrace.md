# A local character factor on a Hecke corner

Let $j:G\to Y$ embed a local action into a global one. `IsSectionExtension A j k`
requires that at each $y\in Y$ there be coefficients $d_i$ and points $v_i$ for
$i$ in a finite type $A$ such that
\[
 k(f)(j(s)y j(t))=\sum_i d_i f(sv_i t)
\]
for all Schwartz–Bruhat tests $f$ and all $s,t\in G$. This condition only
uses the homomorphism property of $j$. It is designed to allow a finite
coefficient average on a cover as well as a single local evaluation.

Fix a compact open subgroup $K$ with normalized indicator $b$. For a
bi-$K$-invariant test $a$, the lemmas `left` and `right` express $k(a)$ by
integrating the left and the right translates of $k(b)$ against $a$. The
proof takes the finite sum outside the integral. Each summand then uses
the appropriate unit identity for convolution with $b$. For the right
identity it changes variables using invariance of the local Haar measure
under inversion.

For an isometric representation $R$ with continuous orbits, let $T$ be a
scalar times the integrated action of $k(b)$, assumed continuous and
compactly supported as a test. `action` identifies the analogous operator
for $k(a)$ with the local corner operator followed in the product by $T$.
`commute` proves equality with the reverse product by Fubini and right
invariance of global Haar measure. The product integrand has compact support
since the local test and $k(b)$ do.

`IsSectionExtension.trace` assumes $T$ is trace class and that occurrences
of an irreducible admissible local model separate operators. It applies
`kpCornerOperator_trace` to obtain the character of $a$ times the trace of
$T$ divided by the dimension of the model's $K$-fixed space. The formula
uses complex division, including zero when the fixed space vanishes.
