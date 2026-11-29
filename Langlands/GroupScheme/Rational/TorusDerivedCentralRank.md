# Rank of a derived group with a central split torus

For a connected reductive group `M` over a field and its actual derived subgroup `D`, let `A` be a closed central split torus and let `T` be a split maximal torus of `M`. The theorem `IsDerivedSubgroup.exists_split_maximalTorus_with_rank_bound` gives a split maximal torus `U` of `D` with `dim A + dim U ≤ dim T`. Dimensions are those of the actual Lie kernels.

The full intersection `U = T ∩ D` is maximal in `D` and split as a closed subtorus of `T`. The maximal central torus `Z` of `M` lies in `T`, hence is split, and contains `A` as a closed subtorus. The central isogeny `Z × D ⟶ M` restricts to an isogeny `Z × (D ∩ T) ⟶ T`. Product dimension and invariance of Lie dimension under a smooth affine isogeny give `dim T = dim Z + dim U`.

The argument uses the central product of Conrad, *Reductive group schemes* (2014), Corollary 5.3.3, and the maximal-torus intersection in Proposition 5.3.4. It supplies the rank bound for the successive centralizers in Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, p. 394.
