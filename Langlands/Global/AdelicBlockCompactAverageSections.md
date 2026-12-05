# Averaged compact tests for adelic block sections

Write \(H=P(\mathbb A_F)\cap K\) for the intersection of the standard block parabolic and the standard adelic compact subgroup. Let \(v\) be a continuous scalar coefficient on the actual Levi, and let \(a\) be a continuous complex-valued function on \(K\). The normalized slice at \(k\) is
\[
C(k,m)=\int_H a(hk)\,v(m\,\operatorname{levi}(h)^{-1})\,dh,
\]
with Haar probability on \(H\).

Right invariance of Haar gives \(C(h_0k,m)=C(k,m\,\operatorname{levi}(h_0))\) by the substitution \(h\mapsto hh_0\). The parabolic half character is one on \(H\). If the translates of \(v\) lie in a finite-dimensional realized coefficient space, pointwise integration stays in that space by `InductionStages.integral_mem`. The compact-picture equivalence extends these covariant slices to an actual scalar section.

`CompactPolynomialAverageSectionStatement` takes \(a(k)=p(k_\infty)b(k_f)\). The function \(p\) is a complex-valued polynomial in the real linear coordinates of the mixed archimedean matrix space. The function \(b\) is continuous and right invariant under an open subgroup \(J\) of the finite adelic group contained in its standard integral subgroup. Under the same hypothesis on the translates of \(v\), the extended section has smooth infinite slices, is right \(J\)-invariant, and has finite-dimensional span under right translation by all of \(K\).

The proof expands \(p(xy)\) as a finite sum of products of a polynomial in \(x\) and a polynomial in \(y\). After averaging, the right polynomials give smooth ambient extensions of the scalar evaluations of the slices. The right translates at finite places depend only on a class of the finite integral subgroup modulo \(J\). Together the polynomial decomposition and the finite set of classes bound the compact orbit span. The ambient extensions then give smoothness on the full infinite group by `infiniteSlice_mem_smoothFunctions`.

This construction supplies compact-picture tests for the separating direction of Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995), proof of II.1.12, pp. 99–100, in the scalar normalization of `AdelicBlockScalarSections`.
