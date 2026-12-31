# Descent of prescribed jets to intermediate fields

In the approximation argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.6.6, local conditions are imposed while the rest of the global section varies. The following auxiliary criterion allows a dimension estimate to count those conditions over the field of definition of a possible extra contact.

Take formal discs at marked points over a field $K$ and an embedding $χ:K\to Ω$. In chosen disc coordinates, `MarkedDisc.HasReference` requires that the first $N$ coefficients of the geometric section at all the marks coincide with the images of the corresponding coefficients of a single section over $K$. This only prescribes the jets. The geometric section itself need not descend.

For a factorization $χ=φψ$ through $L$, `HasReference.descend` shows that the geometric tuple in **any** chosen charts over $L$ on the extended discs has coefficients in the image of $φ$. Pull the reference section back to $L$ and compute its tuple there. `tuple_change` expresses scalar extension of a tuple by applying the field embedding to its entries. Functoriality identifies the two ways of pulling the reference section up to $Ω$. Equality of jets survives the change of charts by `jet_eq_extend`.

If $K/k$ is algebraic and $L$ is algebraically closed, `factor_constants` supplies the factorization for every compatible embedding of $L$ into $Ω$. Indeed the image of each element of $K$ is algebraic over $L$ and hence belongs to $L$. For a twisted cameral base, `CameralChartData.rationalMarks_of_reference` uses the discriminant charts on the extended discs to obtain `RationalMarks` in toral coordinates. Distinctness of the centres over $K$ suffices because the map of spectra induced by a field embedding is an epimorphism.
