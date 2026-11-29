# The fundamental group of a connected finite étale cover

Let `f : Y ⟶ X` be a finite étale morphism of connected schemes and `y : Spec Ω ⟶ Y` a geometric
point. The cover `Y` of `X` has a distinguished point in its fibre at `y ≫ f`, the point `y`
itself, and in the theory of the étale fundamental group the homomorphism
`π₁(Y, y) → π₁(X, y ≫ f)` identifies `π₁(Y, y)` with the stabilizer of that point. This serves to
compare the monodromy of a cover of `X` with that of its inverse image to `Y`, as for the
coverings tested after inverse image under `𝔾_m,K' → 𝔾_m,K` in Katz (1986), p. 77. The module `Langlands.Correspondence.Laumon.CoverStabilizer` proves one inclusion of this
identification, for the fibre functors `Scheme.FiniteEtale.fiber` and the homomorphism
`Scheme.FiniteEtale.pullbackPathHom` of weil-conjectures: the stabilizer is contained in the
image. The other inclusion is not proved here. The formulation and the proofs are derived from
the definitions of weil-conjectures and Mathlib's Galois categories.

For a functor `F : C ⥤ FintypeCat`, `fiberKernel F X` is the kernel of the action of `Aut F` on
`F.obj X` (`Langlands.CategoryTheory.Galois.FiberActionKernel`).

## Statements

- `Langlands.CategoryTheory.Galois.eq_one_of_forall_mem_fiberKernel`: for a functor
  `F : C ⥤ FintypeCat`, an automorphism of `F` lying in `fiberKernel F X` for every object `X` is
  the identity.
- `Langlands.CategoryTheory.Galois.mem_range_of_forall_exists_mem_fiberKernel`: let `F` be a fibre
  functor on a pre-Galois category `C`, `G` a compact topological group and `φ : G →* Aut F` a
  continuous homomorphism. If `g : Aut F` is such that for every object `X` there is `a : G` with
  `(φ a)⁻¹ * g ∈ fiberKernel F X`, then `g` lies in the range of `φ`.
- `Langlands.CategoryTheory.Galois.exists_stabilizer_eq_comap`: let `F : C ⥤ FintypeCat.{w}` be a
  fibre functor on a Galois category, `Q` a finite group in `Type w`, `q : Aut F →* Q` a
  homomorphism with open kernel and `H` a subgroup of `Q`. There are an object `X` and a point
  `x` of `F.obj X` whose stabilizer in `Aut F` is `H.comap q`.
- `AlgebraicGeometry.Scheme.FiniteEtale.ofFiniteEtaleHom f`: for a finite étale morphism
  `f : Y ⟶ X`, the object of `X.FiniteEtale` with underlying scheme `Y` and structure morphism
  `f`.
- `AlgebraicGeometry.Scheme.FiniteEtale.tautologicalPoint f y`: for a geometric point `y` of `Y`,
  the point of the fibre of `ofFiniteEtaleHom f` at `y ≫ f` given by `y`.
- `AlgebraicGeometry.Scheme.FiniteEtale.exists_hom_map_tautologicalPoint_eq`: let `f : Y ⟶ X` be
  finite étale with `Y` connected, `Z` a finite étale cover of `X` and `z` a point of its fibre at
  `y ≫ f` such that `pullbackPathHom f y σ • z = z` for every `σ : Aut (fiber y)`. Then there is a
  morphism `φ : ofFiniteEtaleHom f ⟶ Z` of covers of `X` whose map on fibres sends
  `tautologicalPoint f y` to `z`.
- `AlgebraicGeometry.Scheme.FiniteEtale.stabilizer_tautologicalPoint_le_range`: let `f : Y ⟶ X` be
  a finite étale morphism of connected schemes and `y` a geometric point of `Y`. The stabilizer of
  `tautologicalPoint f y` in `Aut (fiber (y ≫ f))` is contained in the range of
  `pullbackPathHom f y`.

## Proofs

- `eq_one_of_forall_mem_fiberKernel`: an automorphism of `F` is determined by its components, and
  the component at `X` is the action on `F.obj X`.
- `mem_range_of_forall_exists_mem_fiberKernel`: for each object `X` the set `S X` of the `a : G`
  with `(φ a)⁻¹ * g ∈ fiberKernel F X` is closed, the kernel being closed
  (`isClosed_fiberKernel`) and `φ` continuous. If `g` were not in the range, the intersection of
  all `S X` would be empty, since an `a` in it satisfies `(φ a)⁻¹ * g = 1` by the previous lemma.
  By compactness finitely many `S X` would have empty intersection; but the hypothesis for the
  coproduct of these finitely many objects (`listCoprod`, `mem_fiberKernel_listCoprod_iff`) gives
  an element in all of them.
- `exists_stabilizer_eq_comap`: `Aut F` acts on the finite set `Q ⧸ H` through `q` by left
  multiplication, and the open subgroup `ker q` acts trivially, so the action is continuous.
  Mathlib's functor `PreGaloisCategory.functorToContAction` is essentially surjective, which gives
  an object `X` and an equivariant bijection between `F.obj X` and `Q ⧸ H`. The point
  corresponding to the class of `1` has stabilizer `q⁻¹(H)`.
- `exists_hom_map_tautologicalPoint_eq`: the point `z` corresponds, under
  `pullbackFiberIso f y`, to a point `z'` of the fibre at `y` of the base change `f^* Z`, and `z'`
  is fixed by `Aut (fiber y)` because the identification is equivariant along
  `pullbackPathHom f y` (`pullbackFiberIso_hom_app_smul`). Let `C` be the connected component of
  `f^* Z` containing `z'` (`fiber_in_connected_component`). The group `Aut (fiber y)` acts
  transitively on the fibre of `C`, which injects equivariantly into that of `f^* Z`, so the fibre
  of `C` is a single point. The fibre of the identity cover `ofFiniteEtaleHom (𝟙 Y)` is also a
  single point, so the structure morphism of `C`, viewed as a morphism to the identity cover, is
  bijective on fibres and hence an isomorphism, the fibre functor reflecting isomorphisms. The
  composite of its inverse with `C ⟶ f^* Z` and the projection `f^* Z ⟶ Z` is a morphism
  `Y ⟶ Z` over `X`, and it sends `y` to `z` by construction.
- `stabilizer_tautologicalPoint_le_range`: let `g` fix the tautological point. By
  `mem_range_of_forall_exists_mem_fiberKernel` (the group `Aut (fiber y)` is compact and
  `pullbackPathHom f y` is continuous) it suffices to find, for each cover `E` of `X`, an element
  `a` such that `g` and `pullbackPathHom f y a` act in the same way on the fibre of `E`. Let `t`
  be the action of `Aut (fiber (y ≫ f))` on that fibre, with image a finite group and open kernel
  `fiberKernel _ E`, and let `R` be the range of `pullbackPathHom f y`. By
  `exists_stabilizer_eq_comap` there are a cover `Z` and a point `z` with stabilizer
  `t⁻¹(t(R))`. The image of `π₁(Y, y)` fixes `z`, so the previous theorem gives a morphism from
  `Y` to `Z` sending the tautological point to `z`; fibre maps being equivariant, `g` fixes `z`.
  Hence `t g = t r` for some `r = pullbackPathHom f y a` in `R`.
