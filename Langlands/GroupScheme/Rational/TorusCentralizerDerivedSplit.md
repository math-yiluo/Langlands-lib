# Centralizers of subtori over a splitting field

Over a field, let `G` be simply connected and let `a : A.toGrp ⟶ G` be a closed subgroup map from a commutative group scheme. Suppose a field extension gives `G` a split maximal torus and splits `A` as a torus. `TorusCentralizerDerivedSplitStatement` asserts that the actual centralizer `M` is connected reductive and its actual derived group `D` is simply connected. Both `M` and `D` have split maximal tori over the given extension.

Over the extension, a maximal split torus containing `A` is conjugate to a supplied split maximal torus of `G`, so it is maximal in `G`. It factors through the represented centralizer and is maximal there. Its full intersection with the derived subgroup is a maximal torus of the derived subgroup. That torus is closed in a split torus, hence split. Reductivity of the centralizer and simple connectedness of its derived group follow from the split-torus centralizer theorems and their field-extension reflection lemmas. The all-test centralizer and scheme-theoretic derived subgroup are represented by closed embeddings.

This gives the centralizer step used in Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, p. 394. The formulation uses the existing split-torus centralizer and maximal-torus intersection results.
