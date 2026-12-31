# From the integrated kernel to the elliptic pairing

`TraceCriterion.ellipticKernelReduction` proves `EllipticKernelReduction` from `EllipticKernel`. Its hypotheses are openness of the strongly regular elliptic locus, compactness of full elliptic stabilizers modulo the fixed center, and the spectral expansion specified there. The proof uses no compatibility between the choices of full stabilizer measures at different points.

## A single quotient and the pointwise factor

Write \(A\) for the fixed center, \(C_x(y)=x^{-1}y\theta(x)\) and \(m\) for the measure data on \(A\backslash G\) provided by the expansion. Take
\[
   J(f,y)=\int_{A\backslash G}\omega(x)f(C_x(y))\,dm(Ax).
\]
Fix a strongly regular elliptic \(p\) with full stabilizer \(Z\). A compact set in \(Z\backslash G\) lifts to a compact set of representatives in \(G\). The image of \(Z\) in \(A\backslash G\) is compact by hypothesis and admits a similar lift. Products of the latter representatives with the former ones cover the inverse image of the original compact set modulo \(A\). Consequently the pushforward of \(m\) to \(Z\backslash G\) is finite on compact sets. It is regular by the topology of the quotient, nonzero, and right invariant by equivariance. `exists_pos_smul_eq_of_rightInvariant_quotient` compares it with the given full quotient measure by a scalar \(k>0\).

The orbital comparison adapts the two character cases of `SimultaneousTransfer.centralizerIndex`. When \(\omega\) kills \(Z\), the integrand descends and the pushforward formula multiplies the unnormalized full orbital integral by \(k\). Otherwise `orbitalCharacter` applied to a stabilizer element forces \(J(f,p)=0\), since its conjugation on \(A\) is the identity. The full orbital integral then also vanishes by definition. In both cases take \(c(p)=k/D(p)^{1/2}\), using `TwistedSemisimple.movingDet_ne_zero` for strict positivity. Off the elliptic locus the proof chooses \(1\).

## Local constancy and compact support

On the slice through \(p\), `RegularSlice.compact_regular` bounds \(C_x(p)\) in a fixed compact set whenever \(C_x(q)\) meets the support of \(f\) and \(q\) is sufficiently near \(p\). Properness of the semisimple orbit via `RegularSlice.compact_cosets` therefore bounds \(Zx\). The compact lifts above bound \(Ax\). For general nearby \(y=C_g(q)\), `EllipticSlice` allows \(g\) in a compact identity neighborhood. Applying the bound to \(gx\) and multiplying the representatives on the left by \(g^{-1}\) gives a common compact set of representatives for \(Ax\), since \(A\) is central.

The tube lemma and local constancy of \(f\) give \(f(C_x(y))=f(C_x(p))\) uniformly on these representatives for \(y\) near \(p\). Outside their image both integrands vanish. The weighted functions on the fixed quotient thus agree everywhere, giving the asserted local value of \(J\). Openness keeps the neighborhood in the locus.

Finally take the auxiliary test to be the indicator of the compact open elliptic set \(V\). Compact induction on \(V\) combines the local bounds into a single compact bound on the quotient variable. The kernel has compact support in the product and is continuous by passage through the open quotient map. Fubini applies and integrating in the quotient variable first gives \(\int_V J(f,y)\,dy\). The other order gives the spectral integral by hypothesis with one family and weights for all \(f\), as required.
