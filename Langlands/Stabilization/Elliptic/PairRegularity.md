# Strong regularity under comparison of dual tori

`PairRegularityStatement` isolates a geometric centralizer calculation for the existence argument of R. Kottwitz, *Stable trace formula: elliptic singular terms*, Lemma 9.7, p. 396. It assumes `Langlands.Endoscopy.TwistedTransferFactor.StrongRegularityStatement` at universe zero, whose first part detects the full centralizer on geometric points from the Weyl stabilizer.

Let $G,H$ have dual models over a number field $F$, with $H$ connected reductive. Take a strongly regular elliptic representative $r$ in $G$ with torus $T$ and a choice of maximal torus $S$ in $H$. Suppose we have an isomorphism $f:S_{\bar F}\to T_{\bar F}$ and a homomorphism $j$ of the ambient complex matrix groups mapping $\widehat H$ into $\widehat G$. Assume that the dual embeddings satisfy

$$j(\iota_S(\widehat f(z)))=\iota_T(z)$$

for every point of $\widehat T$, with $\widehat f$ given by pullback along the cocharacter map of $f$.

If $t\in S(\bar F)$ maps to the point of $r$ under $f$, the full subgroup functor centralizing the image of $t$ in $H_{\bar F}$ is represented by the inclusion of $S_{\bar F}$. The criterion allows the matrix homomorphism to incorporate conjugation by a witness of admissibility. No rationality of $f$ or ellipticity of $S$ is assumed.
