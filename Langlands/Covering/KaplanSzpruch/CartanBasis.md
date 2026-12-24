# Cartan decomposition and an Iwahori basis

`exists_cartan_basis` supplies the rational group input for the uniform conjugation argument in Kaplan–Szpruch, §2, Lemmas 2.2–2.3 (pp. 4365–4366). See `LocalSplittings.md` for the exact references including Renard V.5.2. It uses the actual point subgroups throughout.

Choose a maximal split torus $S$ and a generic integral cocharacter $ν$. The empty subset of the simple roots for $ν$ and $-ν$ gives two standard minimal parabolics. `minimalPair` uses the represented standard inclusions, `parabolicDynamic` and `isGeometricUnipotentRadical_empty`, with the ground-field comparison for the affine parabolic. Evaluating the representing equalities gives exactly the pairs in `IsParabolicPair`. `standardTripleProduct_injective` gives uniqueness for the multiplication $U^-\times M\times U\to G(F)$, using relative root negation and the standard cocharacter $ν$ itself.

The middle subgroup $T$ is `C0 S i`, the image of the uniformizer section of the cocharacter lattice. Finite generation follows from finiteness of the lattice as a module over the integers. The empty-index Levi is the torus centralizer for either sign of the cocharacter. Thus $T$ belongs to both parabolics and commutes with this Levi.

`jointSpecialCompactBasisExistence` gives a single special compact subgroup $K_0$ and both the Cartan comparison and a simultaneous standard basis there. `specialCompactSectionMap_bijective` and the finite transversal $A$ of the dominant comparison express each element as
$$
 k_1\,t\,j(f)\,k_2,\qquad k_1,k_2\in K_0,\quad t\in T,\quad f\in A,
$$
where $j$ includes the torus centralizer. The single compact set $C=K_0\cup j(A)K_0$ therefore suffices for $G(F)=CTC$. Finally, evaluating the basis at the empty subset gives arbitrarily small compact open subgroups with the Iwahori decomposition by literal intersections. No condition that a fixed small subgroup be normalized by the whole Levi is used.
