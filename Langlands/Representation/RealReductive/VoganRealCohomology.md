# Real parabolic induction after derived induction

For a real parabolic pair $P$ and a map $i$ into the pair of its parabolic Lie algebra and compact Levi, `P.realInductionMap i` is the composite with the inclusion into the ambient Harish-Chandra pair. This construction packages the order of induction in which real parabolic induction is applied last.

Suppose a surjective intertwiner $f:X\to Y$ lifts to $g:U\to V$ through counits $c:U\to X$ and $d:V\to Y$ of real parabolic coinduction. Compact semisimplicity gives a compact Levi equivariant section $s$ of $f$. The compact Frobenius correspondence lifts $sd$ to a compact map $r:V\to U$ with $cr=sd$. Then $dgr=fcr=d$, so uniqueness for the same correspondence gives $gr=1$. This proves `real_preserves_surjections`.

For `derived_realInductionMap`, take the complexes witnessing a degree $n$ derived right adjoint along $i$ and apply real parabolic coinduction termwise to the second complex. The preceding surjectivity result allows `IsRightAdjointComplex.cohomology` to identify its new degree $n$ cohomology with coinduction of the given degree $n$ value. Composition of the termwise adjunctions finishes the proof. Finally `derived_realParabolicInducedHC` specializes this to the normalized coefficient of an admissible Hilbert representation using `realParabolicInductionAdjoint`.
