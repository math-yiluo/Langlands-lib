# Conjugacy from agreement on the smaller torus

`rigid` compares a central isogeny and another homomorphism agreeing on a maximal torus. The common finite torus restriction and the equality of Lie dimensions supplied by the first isogeny show that the second homomorphism is an isogeny too. The relative reductive isogeny rigidity theorem gives conjugacy on an fppf cover. A member above the unique point of the base has a complex point by local finite type over the algebraically closed field. Pulling the local conjugator back to this point suffices.

For the internal deduction in `Cover.unique`, start with any homomorphism on the smaller group agreeing with `emb` on its torus points. Keep the original map on the central factor. Its image commutes with every target point by surjectivity of the cover on complex points. Smoothness upgrades this to scheme centrality, so `prodHom` extends the new homomorphism across the central factor. The two product maps agree on every product torus point by the two factor inclusions. The source torus is smooth and the target separated, so this equality holds on the torus as morphisms.

Apply `rigid` to the product maps and restrict the resulting equation to the first factor. By `Cover.generate` the target conjugator is a central point times an image point. The central term cancels, leaving conjugation by an element of the original source.
