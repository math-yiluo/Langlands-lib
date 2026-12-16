# Simultaneous Cartan replacement on a finite spectral sum

In `KPArchRadial`, `DependsOnFiniteTraces χ l` means that equality of a fixed
finite set of values of the system $\chi$ at two parameters forces equality
of $l$ there. A character itself has this property, as does any element of
their linear span by induction on the span. For a finite set of factors one
can take the union of their determining sets.

`DependsOnFiniteTraces.replacement` applies this union argument on both
sides of a finite weighted trace identity. Suppose that for every pair of
finite character sets there is one parameter in $S$ agreeing with the target
$x$ on both sets. Applying the identity at that parameter and changing each
term back to its value at $x$ proves `FiniteTraceReplacement`. The finite
sets can change with the spectral sum.

`sectionCartanReplacement` supplies the simultaneous interpolation step
from `exists_kpSectionCartanPair` under its local hypotheses. There are two
maps from the common parameter space to test functions, one linear and one
on the cover. At $x$ their values must be the prescribed Cartan tests. The
set $S$ must realize each anti-genuine matched pair of strict interpolants
with the same coefficients on both sides. Take as characters the ordinary
admissible irreducible distributions and the genuine competitor distributions,
using independent Haar measures. The two finite determining sets remain finite
after restricting to representations with cell-level invariants. The Cartan
pair theorem therefore produces one simultaneous match, and its two trace
identities give the interpolation required by the abstract argument.

This yields the replacement hypothesis of `HasSpectralMoments.compare_mul`
for spectral factors depending on finitely many of these local characters.
