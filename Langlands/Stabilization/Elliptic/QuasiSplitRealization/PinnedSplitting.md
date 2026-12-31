# Homomorphic choice of implementing matrices for pinned automorphisms

Let `G` be an affine group scheme over $\mathbb C$ with a split pinning `p`, and let `ρ : MatrixRepresentation G (Fin n)` be a matrix representation. `Implements ρ x σ` (from `QuasiSplitRealization.OuterAction`) says that conjugation by the matrix $x$ acts on the image of the complex points as the scheme automorphism $\sigma$ does: $\rho(\sigma(y)) = x\rho(y)x^{-1}$ for all $y\in G(\mathbb C)$.

The pinned lift `p.basedRootDatumAutLift` (from `Langlands.GroupScheme.Reductive.PinnedAutomorphismLift`) sends each automorphism of the based root datum to an automorphism of `G` preserving the pinning. `implementedAut ρ p` is the subgroup of based automorphisms $e$ whose pinned lift is implemented by some matrix. The main result, `exists_implementedAut_section`, says the following. If `G` is reduced and locally of finite type and `ρ` is semisimple, then matrices implementing these lifts can be chosen as a group homomorphism `implementedAut ρ p →* ComplexGL n`.

## Implementation and intertwining

* `intertwines_conjugate`: the matrix of a complex point $g$ of $\mathrm{GL}_n$ intertwines `ρ` with its conjugate `ρ.conjugate g`.
* `standard_rationalMatrix_comp`: the complex matrix of a point of `G` is the standard matrix of its image in $\mathrm{GL}_n$.
* `restrict_eq_conjugate` (for reduced `G`, locally of finite type): if $x$ implements $\sigma$ on complex points, then the restriction of `ρ` along $\sigma$ equals the conjugate of `ρ` by $x$ as morphisms of group schemes. Both are morphisms from the reduced scheme `G` that agree on complex points (`hom_ext_rationalPoints`).
* `Implements.intertwines`: consequently $x$ intertwines `ρ` with `ρ.restrict σ`.
* `implements_one`, `implements_inv`: the identity matrix implements the identity, and $x^{-1}$ implements $\sigma^{-1}$ when $x$ implements $\sigma$. With `implements_mul` this makes `implementedAut ρ p` a subgroup.

## The action on the operator module

* `operatorEndEquiv` and `operatorGL` let matrices act on `OperatorModule ρ` (the space $\mathbb C^n$ as a module over `OperatorAlgebra G`, from `MatrixRepresentation.OperatorModule`). `operatorGL_toModule` computes this action, `operatorGL_injective` says it is faithful, and `exists_operatorGL_eq` says that every invertible $\mathbb C$-linear endomorphism comes from an invertible matrix.
* The based automorphisms in `implementedAut ρ p` act on the character lattice of the pinned torus through their weight maps (`implementedAut_smul_def`).
* `implements_one_iff` (for reduced `G`, locally of finite type): a matrix implements the identity automorphism exactly when it acts on `OperatorModule ρ` by a module endomorphism. One direction is `Implements.intertwines` with `restrict_id` and `Intertwines.toModuleMap`. The other is `intertwines_toMatrix'` with `Intertwines.rationalMatrix`.
* `mem_highestSpace_of_implements`: suppose $x$ implements the pinned lift of a based automorphism $e$. Then the action of $x$ maps the highest space of weight $\lambda$ (`highestSpace` for the weight spaces `p.moduleWeightSpace ρ` and the dominance order `p.weightLE` of `Langlands.GroupScheme.Rational.OperatorHighestSpaces`) into the highest space of weight $e(\lambda)$. This is `mapsTo_highestSpace_of_map` with $\sigma$ the weight map of $e$. Three facts are checked.
  * The weight map preserves the dominance order, because it permutes the simple roots (`weightMap_mem_positiveRootMonoid_iff`).
  * $x$ maps weight spaces to weight spaces along the weight map. This follows from `Implements.intertwines`, `mulVec_mem_representationWeightSpace` and `representationWeightSpace_restrict_iso_weightMap`. The action of the pinned lift on the torus is described by `basedRootDatumAutTorusLift_character` and `basedRootDatumAutLift_square`.
  * $x$ maps stable subspaces to stable subspaces (`isStableSubspace_of_rationalMatrix` with `implements_inv`).

## The section

`exists_implementedAut_section` applies `IsHighestWeightModule.exists_monoidHom` of `Langlands.Algebra.HighestSpaceSplitting` to the following data:

* the group $\Gamma$ = `implementedAut ρ p`, acting on characters through weight maps;
* $Q=\mathrm{GL}_n(\mathbb C)$ acting through `operatorGL`;
* $\mathrm{Imp}(e)$ the set of matrices implementing the pinned lift of $e$.

The hypotheses hold as follows.

* The sets are nonempty by definition of `implementedAut`.
* They are closed under products and inverses by `implements_mul` and `implements_inv`, since the pinned lift is a homomorphism.
* $\mathrm{Imp}(1)$ is described by `implements_one_iff`.
* Invertible endomorphisms come from matrices by `exists_operatorGL_eq`.
* The highest spaces are mapped correctly by `mem_highestSpace_of_implements`.
* The highest-weight hypotheses hold by `SplitPinning.isHighestWeightModule`, which needs `ρ` semisimple.

## Mathematical origin

This makes precise the third step of the argument recorded in the Markdown of `Langlands.Stabilization.Elliptic.OuterActionLift`. A matrix implementing a pinned automorphism $\varphi$ maps highest-weight vectors of weight $\lambda$ to highest-weight vectors of weight $\varphi(\lambda)$. It is determined by these restrictions, and compatible choices along the orbits of the pinned automorphisms on the highest weights give a multiplicative family. The pinned lift of based automorphisms is that of Conrad, *Reductive group schemes* (2014), Definition 1.5.4 and Proposition 1.5.5.
