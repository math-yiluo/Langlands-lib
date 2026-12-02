# Density comparison for a volume pushforward

Let \(X,Y\) be locally compact Hausdorff, totally disconnected, second
countable spaces with Borel measurable structures. Let \(\mu,\nu\) be
measures on \(X,Y\) respectively, finite on compact sets, with \(\nu\)
positive on nonempty open sets. Suppose a continuous map \(p:X\to Y\) has
a linear test pushforward \(P\) for these measures. If locally integrable
complex functions \(\theta\) on \(Y\) and \(\sigma\) on \(X\) satisfy
\[
  \int_Y\theta\,P(a)\,d\nu=\int_X \sigma\,a\,d\mu
\]
for every Schwartz–Bruhat test \(a\), `volumeDensityComparison` gives
\(\theta\circ p=\sigma\) almost everywhere for \(\mu\).

For a compact clopen set \(C\subseteq X\), the pushed measure
\(p_*(\mu|_C)\) has the locally constant nonnegative density \(P(1_C)\).
Integration with this density gives the integral of \(\theta\circ p\)
on \(C\). The test identity then gives equality of the two integrals on
every compact clopen set. Integrable uniqueness on each compact clopen
restriction and a countable open cover give the claimed equality.

If \(\mu\) is also positive on nonempty opens, `exists_open_ae_of_testPushforward`
transfers a measurable condition in the other direction. Given \(x\in C\)
with \(C\) compact clopen, a condition on \(p(z)\) holding for almost every
\(z\) for \(\mu|_C\) holds for \(\nu\) almost everywhere on some open
neighborhood of \(p(x)\). The pushforward density is positive on the open
fiber of its value at \(p(x)\). Otherwise the inverse image of that fiber
would intersect \(C\) in a nonempty open set of measure zero.

These are consequences of the volume test pushforward identity and
local uniqueness of densities. They express the almost-everywhere
density comparison used in Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups*, AMS, 1999, Lemma 6.9 and
Corollary 6.12, printed p. 41.
