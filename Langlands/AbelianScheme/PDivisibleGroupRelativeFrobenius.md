# Relative Frobenius on the abelian \(p\)-divisible group

`Langlands.AbelianScheme.pDivisibleGroupRelativeFrobenius` constructs the
map from \(A[p^\infty]\) to its base change along an iterate of Frobenius
on the affine base. It restricts the relative Frobenius of \(A\) to its
actual kernel tower and uses `pDivisibleGroupBaseChangeIso` to express
the target as the pullback of that tower.

`pDivisibleGroup_relativeFrobenius_fst` computes the first pullback
projection of the map on level \(n\). Composing with \(A[p^n]\hookrightarrow
A\) gives the inclusion followed by absolute Frobenius on \(A\), by the
kernel restriction and base change formulas. Naturality of absolute
Frobenius and cancellation of the closed immersion then give absolute
Frobenius on \(A[p^n]\). The second projection is the structure map
because the comparison is a morphism over the base.

Waterhouse, *Abelian varieties over finite fields*, §§1.2–1.3
describes the tower \(A[p^\infty]\) and its Frobenius to the base-changed
tower over a perfect field. The construction here uses the scheme
pullbacks over an affine base of characteristic \(p\).
[Published article](https://www.numdam.org/articles/10.24033/asens.1183/)
