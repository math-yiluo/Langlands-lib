# Weyl integration on a Kazhdan–Patterson covering

`Langlands.KazhdanPatterson.kpWeylIntegrationFormula` proves
`KPWeylIntegrationFormulaStatement` for the supplied Haar measures on the
cover and the full preimages of the rational tori. Formula (14.1) of
Flicker–Kazhdan integrates over the elliptic set modulo the center. In §15
they use the Weyl formula to integrate the product of a genuine character and
an anti-genuine test function over the group. The Lean proof treats the full
group and takes integrability of the product as its analytic hypothesis.
[Flicker–Kazhdan, *Metaplectic correspondence* (1986), pp. 73–74](https://doi.org/10.1007/BF02699192)

## Haar and quotient measures

The covering projection \(p\) and its restrictions to the lifted tori are
proper surjective homomorphisms. Their pushforwards of the given Haar
measures are Haar measures. The linear group is unimodular and the rational
tori are commutative. Pushing forward the right translation formula for
Haar measure shows that the modular scalar upstairs is \(1\), by
evaluating the resulting measure equality on a compact set of positive
measure. Thus the given measures upstairs are right invariant. Their
regularity gives compatible measures on the left coset spaces of the
lifted tori.

The proof applies `Langlands.BaseChange.weylIntegrationFormula` to the
pushforward measures. For a good regular \(t\) over a point of \(T\), the
linear centralizer is \(T\) and the covering centralizer is \(p^{-1}(T)\).
The centralizer measure upstairs is the supplied lifted torus measure
transported along that equality. The projection induces a homeomorphism
between the two centralizer left coset spaces. A normalizing function for
the downstairs centralizer measure pulls back to one for its covering
centralizer measure. The compatible-measure integration identity applied
to these two functions identifies the pushforward of the upstairs quotient
measure with the downstairs quotient measure. Under the homeomorphism,
conjugation of \(t\) projects to conjugation of \(p(t)\), which transfers
integrability and equality of the orbital integrals of a pulled-back
function. These measures are chosen before the functions to be integrated.
[Ordinary Weyl integration for `GL_n`](../../BaseChange/WeylIntegrationFormula.md)

## Descent and integration

The two central transformation laws cancel in the product \(\chi f\), so
it is the pullback of a function on the linear group. To show that the
descended function is integrable, the proof takes a measurable representative
of the product upstairs and a measurable null set containing the points where
it differs. The saturation of that set under the countable kernel remains
measurable and null by left invariance. The Borel quotient property of the
surjective projection then gives a measurable representative downstairs,
equal almost everywhere to the descended function. Integrability follows
by the pushforward identity.

If a regular lift \(t\) fails the good-element condition, some lift of a
linear centralizer element conjugates \(t\) to \(a t\) for a nonidentity
kernel coefficient \(a\). Conjugation invariance and genuineness give
\(\chi(t)=\varepsilon(a)\chi(t)\), so faithfulness forces \(\chi(t)=0\).
The descended product therefore vanishes on the whole linear conjugacy
class of \(p(t)\). Together with the equality of orbital integrals at
good regular points and the zero extensions at singular points, this
identifies each weighted integrand upstairs with its pullback from the
torus downstairs. Measure preservation transfers the almost-everywhere
orbital integrability, the outer integrability, the \(L^1\) norm sums and
the integral identity.
