# Compact Künneth and the trace-normalized relative product

`CompactKunnethTraceStatement` compares the compact Künneth formula with the product used for the relative homology action in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.1–7.4.3 (pp. 117–118). It uses the bounded constructible complexes over the same field and with the same coefficients as `RelativeKunneth`.

Write \(g:G\to S\), \(f:X\to S\), \(p:Z\to G\), \(q:Z\to X\) for a cartesian square of separated finite type schemes over a field of prime characteristic different from \(\ell\). Set \(T_G=\mathbf1_G(d)[2d]\), \(B=g_!T_G\) and \(A=f_!\mathbf1_X\). In `compactSupportKunnethIso` of `Langlands.External.Weil435.PoincareDuality.CompactSupportKunneth` take the first projection to be \(q\), the second \(p\), and use coefficients \(\mathbf1_X,T_G\), respectively. This gives
\[
  (fq)_!(q^*\mathbf1_X\otimes p^*T_G)\simeq A\otimes B.
\]
`compactKunnethProduct` starts at \(B\otimes A\), uses the derived braiding and applies this isomorphism backwards. `compactProductReduction` then uses composition of compact images and applies \(f_!q_!\) to the inverse unit constraint on \(q^*\mathbf1_X\), the left unitor, and a chosen isomorphism \(r:p^*T_G\simeq T_Z\). The result lands in \(f_!q_! T_Z\). There is no shift on the unit on \(X\) or additional scalar sign beside the braiding.

The resulting map is `relativeKunnethMap` for every \(r\). If \(g\) is smooth of relative dimension \(d\), exactly one \(r\) satisfies `IsRelativeTraceComparison`. This requires the composite
\[
  f^*g_!T_G\xrightarrow{\mathrm{Ex}_!}q_!p^*T_G
  \xrightarrow{q_!r} q_!T_Z\xrightarrow{\operatorname{Tr}_q}\mathbf1_X
\]
to equal \(f^*\operatorname{Tr}_g\) followed by the inverse unit constraint of \(f^*\). For this choice, composing the product with \(f_!\operatorname{Tr}_q\) gives \(\operatorname{Tr}_g\otimes\mathrm{id}_A\) followed by the left unitor. This last equality uses the smooth trace normalization in addition to compact Künneth.
