# Constituent lists for every presentation

`NormalizedTests` combines supported comparisons for ordered transfer and intertwining words with principal transfer, action laws, the even orthogonal hypotheses and the geometry of the parabolics. Its purpose is to derive the constituent lists required in `SupportedTests`. This is an internal reduction for the local intertwining relations of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.6 and 1.10, especially pp. 29–32.

## The two parabolic calculations

* If the number of linear blocks is zero, the residual key equals the target. `ParabolicModel.AtIdentity` expresses the identity parabolic after this identification of the groups. `EmptyGeometry` imposes that geometry for every empty presentation. Repeated blocks may be permuted by the placing equivalence. `EmptyGeometry.lists` works independently of that equivalence. It contracts the empty tensor product to the scalar field and evaluates sections at the identity. The resulting representation equivalence and its inverse give the inclusion and projection of a singleton list, with the residual label itself as target label.
* If there are linear blocks, the residual degree is strictly smaller, so the target degree is positive. Under preservation of dimension by conjugate duality, the comparisons give the kernel traces for the whole presentation. The action laws then give descent there and evaluation gives `WholeModel`. Now `NormalizedTests.positive` uses `WordComparisons.lists_of_unitary` to get splittings and target unitarity whenever the inductions at that presentation are unitarizable.

## Use over a nonarchimedean local field

`LocalSystem.supported_of_strings` applies `proper_ind_unitary` to the proper induction underlying each positive presentation, using the given normalization. The smaller-degree component claims supply unitarity of the residual packet, and `TowerStrings` supplies the input for the general linear forms. `NormalizedTests.supported` combines the two calculations. In particular there is no prior decomposition hypothesis and no invocation of the target packet's unitarity.

`selected_of_strings` gives `SelectedMixed` with the additional hypothesis that outside the distinct good case there is a presentation with a positive number of linear blocks. Such a presentation uses self-dual linear blocks. This argument does not give its existence for a general proper induction. The supported comparisons, operator laws and the parabolic and even orthogonal conditions are still hypotheses.
