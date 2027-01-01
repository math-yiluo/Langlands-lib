# Proof of the truncation criterion

`springerTruncationCriterion` proves `SpringerTruncationCriterionStatement`.
Fix the split pinning, the centralizer comparison and a generically regular
semisimple disc parameter over an algebraically closed field $K$ in good
characteristic. Let $l$ lift the Picard component quotient modulo torsion.
The lattice translates of one stage cover the Springer fibre on $K$-points
exactly when every sequence of loops $g_n$ with $g_n^{-1}\cdot\gamma$
integral has a subsequence that can be made bounded by left multiplication
by centralizer loops. This isolates the pointwise truncation problem in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.4, p. 43. The
criterion leaves the valuation estimate and projectivity of the quotient
as separate questions.

The proof passes through `OrbitInterpolation`. Write $R=\prod_{i\in\mathbb N}K$
and use subscripts for evaluation at the projections $R\to K$. For every
sequence of Springer points $x_n$ over $K$, this property asks for a strictly
increasing $\phi$, Picard points $u_i$ over $K$ and one Springer point $y$
over $R$ such that $u_i\cdot x_{\phi(i)}=y_i$ for every $i$.

## From a stage to interpolation and back

If lattice translates of a single stage cover the fibre, move every point
back into that stage by an inverse lattice element. Since the stages have
finite type, `stageBound` interpolates a subsequence of the resulting points.
Conversely, suppose no stage works. Choose a sequence whose $n$-th term
escapes all lattice translates of stage $n$. Apply `OrbitInterpolation`.
By `picardSequence`, write $u_i^{-1}=l(j_i)z_i$ for one Picard point $z$
over $R$. Some stage $m$ contains $w=z\cdot y$, and naturality puts $w_m$
in stage $m$. But
$$
l(j_m)\cdot w_m=(l(j_m)z_m u_m)\cdot x_{\phi(m)}=x_{\phi(m)}.
$$
Since $\phi(m)\ge m$, stage $\phi(m)$ contains $w_m$ as well. This
contradicts the choice of $x_{\phi(m)}$.

## From interpolation to bounded representatives and back

Use `SpringerDatum.loopCriterion` to form Springer classes from loops
with integral orbit. Given `OrbitInterpolation`, represent the Picard
translations by centralizer loops using `fieldCosetComparison` over the
algebraically closed field $K$. The coset formula `functorAction_coset`
identifies the translated loops as representatives of the coordinates
of a single Grassmannian point
over $R$. By `sequenceLoops` this point has a loop representative. It differs
from the prescribed representatives by right multiplication by integral
loops, which also assemble over $R$. Thus the prescribed representatives
come from a loop over $R$, giving boundedness by `sequenceLaurent` for
each global function separately.

Conversely, lift each Springer point to a loop over the field. Bounded
centralizer translates on a subsequence assemble by `sequenceLaurent` into a
loop over $R$. Its class belongs to the Springer fibre because the inclusion
is closed on affine tests by `springerClosed`. Indeed each projection $R\to K$
kills the defining ideal by the coset formula, so the ideal is zero. The
resulting product-ring point has the required translated coordinates.
