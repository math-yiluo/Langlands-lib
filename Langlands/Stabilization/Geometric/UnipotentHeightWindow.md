# Restricting the original height on unipotent distributions

The product of geometric tests at the original and added places is defined by zero extension when the restriction fails the original central height condition. A finite tensor evaluated directly on the enlarged height domain need not have this vanishing property. For the extended unipotent distributions in the product expansions of Arthur, *A stable trace formula I*, §7 (7.3)–(7.4) and §10, pp. 139–140, the distinction disappears. This module proves the needed support assertion from the height and distribution definitions.

For `V ⊆ S`, `originalDomain` is the locus in the enlarged height domain where the restriction lies in the domain at `V`. Assume that `V` contains all infinite places.

1. `isLocallyConstant_localHeight` projects the locally constant full finite height to the global character dual. On each component of the enlarged height domain, multiplicativity makes the original condition equivalent to the added height lying in the central height image. Simultaneous local constancy at the finitely many added places then proves that `originalDomain` is open and closed.
2. A point that is a product of a central element and a locally unipotent tuple lies in this locus. The restrictions of both factors satisfy the height condition by `centralHeight` and `unipotent_mem_domain`.
3. When tests agree on that open set, the closure of the nonzero locus of their difference is contained in the complement. Its support therefore misses every central translate of the unipotent set. `unipotentSupported_of_mem_span` gives equal evaluations throughout the identity part. Taking closures here permits distributions sensitive to derivatives.
4. `endoscopic_tensor_of_restriction` applies the result to an extended product with unipotent part and computes its evaluation using the two factors. It assumes agreement of functions only on the indicated locus. Both functions must belong to the enlarged test space.
