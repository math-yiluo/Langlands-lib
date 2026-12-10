# Derivative bounds for normalized split averages

`CoverSchwartzFamilyBoundedOn` means that on the given parameter set each
canonical mixed orbit word is uniformly bounded in the pointwise norm
and each weighted \(L^1\) coordinate is uniformly bounded in norm.
The bound may depend on the word and the weight.

On a finite central cover, fix a minimal parabolic pair, a compact set of
induction parameters, and a compact seed. Assume the Schur scalar has a
positive uniform lower bound on that set. If the untranslated Schwartz
family satisfies `CoverSchwartzFamilyBoundedOn`, each pointwise word and
weighted \(L^1\) coordinate of the normalized split average at time
\(n \in \mathbb N\) is bounded by \(C D^n\|u\|\) for the input compact
section \(u\). Here \(C\ge 0\) and \(D\ge 1\) may depend on the word and
weight.

The proof expands the translated word in a finite Lie basis and
bounds the scale of the translating element geometrically in \(n\).
Cauchy–Schwarz bounds the norm of the compact density by
\(\|\mathrm{seed}(1)\|\|u\|\). Averaging multiplies the translated
derivative bound by the density norm and the compact measure mass.
Multiplication by the kernel normalization adds its own geometric
factor.

This is the mixed derivative estimate for the translated tests used
in Bernstein–Krötz, *Smooth Fréchet Globalizations of Harish-Chandra
Modules*, §12.1.5, equation (12.4) and Lemma 12.7. The estimate uses the
finite-cover algebraic scale and the normalized compact split kernel.
