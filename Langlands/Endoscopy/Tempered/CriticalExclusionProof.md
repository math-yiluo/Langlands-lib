# Vanishing of the inducing and proper terms off the image of transfer

For the first part of `criticalExclusion`, the lack of detection rules
out a selected inducing space with an element and rules out a nonzero
prediction. Each proper component vanishes on symmetric tests. The empty
tensor family sums to zero and satisfies all the degree and label conditions
of `SiteSources.Product`, which supplies the remaining clause of `Sources`.

For the second part, `Excluded.outside` says that the parameter class has
no preimage under the site's transfer. Any point of a selected fibre would
give such a preimage. Every proper component is obtained by regrouping
through a composite map with the same final transfer. Its coefficient
at the parameter class is zero by `Finsupp.mapDomain_of_notMem_range`.
This leaves exactly the prediction alternative of `Detected`.
