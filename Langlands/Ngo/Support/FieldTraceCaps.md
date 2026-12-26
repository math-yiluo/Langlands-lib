# The smooth action trace over a field

`FieldTraceCapsStatement` relates the morphism in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2, p. 117, to integration of ordinary classes in the degree of the Tate module (§7.4.6, p. 119).

Let \(G\) be a proper smooth group of relative dimension \(d\) over a field of positive characteristic distinct from \(\ell\), acting on a proper \(M\). Use \(\overline{\mathbf Q}_\ell\) coefficients. Let \(Z\) be proper with projections \(p,q\) exhibiting \(G\times M\), and let \(m\) be the action. Write \(g,f\) for the structure maps of \(G,M\), and \(T_W=\mathbf1_W(d)[2d]\). The coordinates \((p,m)\) also exhibit a product and \(m\) is smooth of relative dimension \(d\). There is a unique \(r:p^*T_G\simeq T_Z\) for which compact base change along this **action** square carries the trace of \(g\) to the trace of \(m\) in the sense of `IsRelativeTraceComparison`.

Use that same \(r\) for Künneth in the **projection** square \((p,q)\). Its map is an isomorphism. Consider the composite
\[
 Rg_!T_G\otimes Rf_!\mathbf1_M
 \xrightarrow{\ K_q(r)\ } Rf_!Rq_!T_Z
 \simeq Rf_!Rm_!T_Z
 \xrightarrow{Rf_!\operatorname{Tr}_m} Rf_!\mathbf1_M.
\]
The middle arrow uses \(fq=fm\). This composite satisfies `RealizesActionTrace`. In that predicate one chooses an identification of the second complex with the compact image of \(M\) and a product model. For every trivialization of the Tate source on \(G\) and corresponding comparison of \(H_c^{2d-1}(G)\) with degree-one homology, there is a normalized action integral \(J\). For each homology element, with corresponding ordinary class \(x\), some shifted unit map into the first complex induces on every ordinary class \(y\) the operator
\[
 y\longmapsto J(p^*x\,q^*y).
\]
The output degree is one less than the degree of \(y\). The predicate only asserts existence of the shifted unit map for each element.

If \(r\) also preserves the trace in the projection square, the displayed composite satisfies `IsRelativeCap`. The uniqueness statement concerns the action square alone. The formula uses proper adjunction to evaluate the external product before integrating, so the Tate comparison in this product can be chosen by the action square.
