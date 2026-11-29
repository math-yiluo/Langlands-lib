# Descent of conjugacy for maximal étale embeddings

`MaximalEtaleConjugacyDescentStatement` descends unit conjugacy for two embeddings of a finite étale algebra after a field extension over which the first image equals its centralizer. The target is a finite-dimensional algebra over the base field.

Decompose the étale algebra into fields and write the geometric conjugating unit in a basis of the extended scalar field. Its coefficients intertwine the original embeddings. For each coordinate idempotent of the étale algebra, choose a coefficient that is nonzero after multiplication by that idempotent. The sum of the chosen projections is an intertwiner, and right multiplication by elements in the first image detects every field coordinate on that sum. Thus the corresponding linear map from the étale algebra is injective.

After scalar extension, divide the constructed intertwiner on the left by the geometric conjugating unit. The result lies in the first image by self-centralization. Injectivity of the extended linear map implies injectivity of multiplication by its preimage in the extended étale algebra. Finite dimension makes that preimage a unit, so the constructed intertwiner becomes a unit and was already a unit over the base field.

`maximalEtaleConjugacyOverField` applies this descent over a separable closure and uses `maximalEtaleEmbedding_selfCentralizer` over the base. This proves the field-center form of the maximal étale Skolem–Noether assertion used in the proof of Proposition 3.1. [Prasad and Rapinchuk, §3](https://arxiv.org/abs/0806.0596)
