# Descent of normalization inside a principal localization

Let \(A \to B\) be faithfully flat with \(A\) Noetherian. If \(s\) is a
nonzerodivisor in \(A\), the integral closure of \(A\) inside \(A[1/s]\) is
finite whenever the integral closure of \(B\) inside \(B[1/s]\) is finite.

The proof uses a common power of \(s\) to clear the denominators of a finite
set of module generators over \(B\). Membership in the original ring
descends inside the localization because extensions of principal ideals
contract to the original ideals under a faithfully flat map. Thus the same
power of \(s\) puts the inverse image of the second integral closure
inside \(A\). Multiplication by this power embeds the inverse image into a
finite \(A\)-module. Noetherianity makes the inverse image a finite
\(A\)-algebra, so all of its elements are integral over \(A\). Conversely,
integrality is preserved by the map to \(B[1/s]\). This identifies the
inverse image with the first integral closure and proves finiteness.

If \(A\to B/(s^n)\) is surjective for every \(n\), the theorem
`bijective_integralClosureBaseChangeHom_away` also identifies the second
integral closure with the base change of the first. Flatness preserves
the injection of the first closure into \(A[1/s]\), and base change of
this localization gives \(B[1/s]\). For surjectivity, write an integral
element of \(B[1/s]\) as \(b/s^n\) and choose \(a\in A\) and \(d\in B\)
with \(b=a+ds^n\) in \(B\). The image of \(a/s^n\) is integral over \(B\)
because it equals \(b/s^n-d\). The inverse-image calculation shows that
\(a/s^n\) is integral over \(A\). Thus \(b/s^n\) is the sum of two elements
in the image of the natural map.

These are the affine denominator and approximation arguments for the
normalization comparison over a discrete valuation ring. [Stacks Project,
Tag 0BG9](https://stacks.math.columbia.edu/tag/0BG9), [Tag 0C2T](https://stacks.math.columbia.edu/tag/0C2T).
