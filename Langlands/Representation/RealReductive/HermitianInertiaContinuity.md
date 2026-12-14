# Constancy of inertia in a family

`DefiniteGram` tests strict positivity of a scaled complex Gram expression on the coordinate unit sphere. Compactness of that sphere and continuity of the expression give an open set of matrices by the tube lemma. Normalizing the coefficient vector extends the inequality to all nonzero coordinates. Hence the synthesis map is injective and its range realizes a positive dimension bound.

`isOpen_positiveBound` works with a family of complex vector spaces of constant finite dimension. A submodule of sections must take every value in every fiber, and pairings between its sections must be continuous. Lifting a basis of a positive subspace to sections gives the same dimension bound in a neighborhood. This works even when the vector spaces depend on the parameter and have no chosen topology.

Applying openness to both signs shows that each inertia level is open. Existence and uniqueness from `HermitianInertia` show that the complement is open for nondegenerate Hermitian forms. On a preconnected parameter space `inertia_constant` therefore propagates any realized inertia to every point. These lemmas provide the continuity argument for deformation of coefficient weight spaces.
