# Stable Jacquet integration on a free orbit

`truncatedJacquetIntegral` is a complex linear map on smooth induction.
Given a smooth character \(\theta\) of \(U\), an orbit representative \(w\),
a linear form \(\ell\) on the inducing space, and a compact open subgroup
\(K\) of \(U\), its value on \(f\) is
\[
\int_K \theta(q^{-1})\,\ell\bigl(f(w^{-1}q)\bigr)\,d\mu(q).
\]
The integrand is locally constant. The measure \(\mu\) is finite on
compact sets, so the scalar integral is integrable on \(K\). The formula
uses the inducing space through its linear form and requires no topology
on that space.

If \(\mu\) is right invariant, changing variables by right translation
by \(k\in K\) gives the covariance factor \(\theta(k)\). The cutoff
indicator is preserved by that translation. Consequently the integral
vanishes on the span of character relations from every subgroup of
\(K\).

## Stabilization through orbit restriction

`truncatedJacquetIntegral_stabilizes` uses a
`SmoothInducedOrbitLocalization` at \(w\) with trivial stabilizer.
Suppose the localized class of \(f\) corresponds to the class of a
compactly induced function \(g\) on that orbit. The lifting property
gives \(f_0\) with the same class as \(f\) and
\(f_0(w^{-1}q)=g(q)\). The character relations of \(f-f_0\) are
detected by a compact subgroup \(L\) of \(U\). Also, \(g\) has compact
support as a function on \(U\) because the quotient by its trivial
stabilizer is homeomorphic to \(U\).

Compact containment places \(L\), the support of \(g\), and a given
compact open subgroup inside one compact subgroup \(B\). The subgroup
\(B\) is open since it contains an open subgroup. For every compact open
\(K\) containing \(B\), covariance annihilates \(f-f_0\), and integration
of \(f_0\) over \(K\) gives the ordinary integral of
\(\theta(q^{-1})\ell(g(q))\) over \(U\). The cutoff \(B\) works for every
linear form \(\ell\).

## Provenance

Kazhdan and Patterson, *Metaplectic forms* (1984), §I.3, printed
pp. 74–75, introduce the Whittaker functionals by inverse-character
integration along the open cell. The stabilization here is derived
from the actual orbit restriction and the character-localization
relations. Bernstein and Zelevinsky, *Induced representations of
reductive p-adic groups I* (1977), §§1.8(b) and 1.9(a), printed
pp. 444–445, supply the character quotient and compact containment
condition used by the Library's relation detection theorem.
