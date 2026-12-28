# Comparing proper inductions by sections of the component map

This is a derived criterion for the packet and intertwining constructions of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §1.10, pp. 29–31](https://arxiv.org/abs/2410.13504v3). It separates agreement of the inductions from comparison with endoscopic transfers.

`Presentation.classWord` chooses one word above each element of the full component quotient. `sectionValue` evaluates its trace. When the normalized operators descend, `Descent.sectionValue_eq` shows that every word above the same element gives the same value on every test, by constancy of the paired operators on fibers of the component homomorphism.

`SectionsAgree` compares two presentations using only the chosen words. For each class it tests equality on the support prescribed by the representative in the second presentation. In the even orthogonal case `SignedPairs` supplies vanishing of the determinant on the central vector. The determinant therefore descends, so changing the lift preserves the allowed component. The Arthur shift also preserves it.

`SectionsAgree.traces` uses [kernel detection](KernelDescent.md) to obtain descent from the action laws and the normalized indicator traces. It converts section agreement into [proper word traces](ProperDescent.md) with the section of the first presentation as the common function on the quotient.

`ProperModel` records a unitary packet, a matching marking with the residual restriction for each positive presentation, and all the word identities on all tests. `ProperModel.exists_of_sections` assumes a positive reference presentation with finitely generated inductions. For every positive presentation it assumes the action laws, unitarizability, kernel tests, agreement with the reference section and, at full even orthogonal groups, signed pairs. The reference presentation gives the packet. Its unsigned expansion supplies finite generation in all other presentations by [the common character expansion](ProperExpansion.md). Marking and comparison then apply to each of them.

Conversely, `ProperModel.distribution` computes the packet distribution using a section in any positive presentation. The two Arthur shifts cancel in the word identity. This gives uniqueness up to matching of occurrences with labels and pairings, provided a positive presentation exists. The same cancellation recovers the kernel tests and agreement of every pair of sections from a common model. The theorem leaves the two endoscopic character relations and identification with any preassigned target packet open.
