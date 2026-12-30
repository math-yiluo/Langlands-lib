# Removing the torus factor from a simple pole

`fixedPoles` consists of the simple-pole parameters whose lower root
elements, with torus factor one, belong to the positions of the
distinguished class. This normalization reduces the simple-pole part
of the local count in Halleck-Dubé, Lemma 16.21, pp. 159–160, to a
question about parameters. Here the toral coordinates are unramified
and the exceptional root value has valuation one.

First, `torus_scale` applies the root weight to compute conjugation
by an integral element of the pinned torus. Over the separable closure
the multiplier is the value of the corresponding character. Evaluating
at parameter one and using `parameter_mem` descends it to the inertia
fixed field. Since conjugation preserves integrality in both directions,
`scale_integral` gives valuation zero. In particular conjugation carries
a lower simple pole to a lower simple pole (`unit_conj`).

For a fixed position \(a u_-(s)\) with \(a\) toral, `integral_of_lower`
gives integral displacement of \(a\) for the offset of the distinguished
class. This offset is trivial, so `translation_of_intertwiner` writes
\(a=t k\) with \(t\) a rational translation and \(k\) a torus unit.
`translated_mem` checks invariance of positions under translations
using the stabilizer and the exact offset equation. Translating back
by \(t^{-1}\) and removing \(k\) on the right leaves the conjugate
\(k u_-(s) k^{-1}\), still a position by `mem_of_coset`. This proves
`normalize_lower`.

Conversely `lower_separate` shows that if \(t u_-(s)K=u_-(s')K\),
the translation parameter is trivial and \(s'-s\) is integral. The
torus projection forces \(t\in K\), so `translation_integral_iff`
eliminates the translation. The remaining condition is the lower
root coordinate test `lower_fibre`.
