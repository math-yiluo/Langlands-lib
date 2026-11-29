# Objects whose fibre kernel contains the kernel of a given object

Let `C` be a Galois category with fibre functor `F`. The module
`Langlands.CategoryTheory.Galois.KernelGeneration` shows that a property of objects closed under
the finite operations of `C` is determined by fibre kernels at a single fibre functor: if `E` has
the property and every automorphism of `F` acting trivially on `F.obj E` acts trivially on
`F.obj X`, then `X` has the property. In terms of
`Langlands.CategoryTheory.Galois.fiberKernel`, the hypothesis reads
`fiberKernel F E ≤ fiberKernel F X`. This is the categorical form of the fact that a finite
`π`-set on which `π` acts through a quotient `π / N` is built from `π / N` by subobjects,
products, coproducts and quotients. It is used for Katz's special coverings (Katz 1986,
(1.3.1), p. 74, and (1.3.3), p. 75), whose defining conditions in the Library involve two
different geometric points.

## Statements

For these, `C` is a Galois category and `F` a fibre functor, except where noted.

- `exists_map_eq_of_smul_comm`: a map `φ : F.obj X → F.obj Y` with `φ (σ • x) = σ • φ x` for all
  `σ : Aut F` is `F.map f` for some morphism `f : X ⟶ Y`.
- `exists_map_eq_of_stabilizer_le`: for a connected `A`, a point `a` of `F.obj A` and a point
  `x` of `F.obj X` fixed by every `σ` fixing `a`, there is `f : A ⟶ X` with `F.map f a = x`.
- `epi_of_surjective_map`: a morphism that is surjective on fibres is an epimorphism.
- `smul_fiberBinaryProductEquiv_symm_eq_iff`: `σ` fixes the point of `F.obj (E ⨯ Y)`
  corresponding to a pair `(e, y)` exactly when it fixes `e` and `y`.
- `exists_point_smul_eq_iff`: let `P` hold for the terminal object `⊤_ C` and be inherited by
  binary products. For every `E` with `P` and every list `l` of points of `F.obj E`, there are
  an object `Y` with `P` and a point `y` of `F.obj Y` such that `σ • y = y` exactly when `σ`
  fixes every member of `l`.
- `exists_hom_range_fiber`: here `C` is any category with an initial object and binary
  coproducts (instances `HasInitial C` and `HasBinaryCoproducts C`; no Galois-category structure
  is assumed) and `F : C ⥤ FintypeCat` is any functor. Let `P` hold for `⊥_ C` and be inherited by binary
  coproducts, let `O` have `P`, and let `o` be a point of `F.obj O` such that every point of
  `F.obj X` is the image of `o` under some morphism `O ⟶ X`. Then for every list `m` of points of
  `F.obj X` there are an object `Z` with `P` and a morphism `Z ⟶ X` whose map on fibres hits
  every member of `m`.
- `mem_of_fiberKernel_le`: let `P` hold for `⊤_ C` and `⊥_ C` and be inherited by binary
  products, binary coproducts, subobjects (the source of a monomorphism into an object with `P`)
  and quotients (the target of an epimorphism from an object with `P`). If `E` has `P` and
  `fiberKernel F E ≤ fiberKernel F X`, then `X` has `P`.

## Proofs

- **Equivariant maps.** The map `φ` defines a morphism of `Aut F`-sets from
  `(functorToAction F).obj X` to `(functorToAction F).obj Y`. Mathlib's `functorToAction F` is
  full (`PreGaloisCategory.functorToAction_full`), so this morphism is the image of some `f`.
  Then `F.map f = φ`.
- **Maps out of a connected object.** `Aut F` acts transitively on the fibre of a connected
  object (`FiberFunctor.isPretransitive_of_isConnected`). Choose `g z` with `g z • a = z` for
  every point `z` and set `φ z = g z • x`. For `σ : Aut F`, the element `(σ * g z)⁻¹ * g (σ • z)`
  fixes `a`, so it fixes `x`; hence `φ (σ • z) = σ • φ z`. The previous statement then gives
  `f`, and `F.map f a = g a • x = x` because `g a` fixes `a`.
- **Epimorphisms.** A surjective map of finite sets is an epimorphism
  (`ConcreteCategory.surjective_le_epimorphisms`). A fibre functor is faithful, so it reflects
  epimorphisms.
- **Points of products.** Apply `fiberBinaryProductEquiv` and use the naturality of the action
  for the two projections.
- **Powers.** Induction on `l`. For the empty list, take `⊤_ C` and the unique point of its
  fibre, which every automorphism fixes (`fixesFiber_of_isTerminal`). For `e :: l`, take
  `E ⨯ Y` and the point corresponding to `(e, y)`.
- **Coproducts.** Induction on `m`. For the empty list, take `⊥_ C` and `initial.to X`. For
  `x :: m`, choose `f : O ⟶ X` with `F.map f o = x` and take `coprod.desc f g : O ⨿ Z ⟶ X`. The
  point `x` is the image of the image of `o` under `coprod.inl`, and the points hit by `g` are
  hit through `coprod.inr`.
- **Main statement.** Apply the power statement to the list of all points of `F.obj E`. This
  gives `Y` with `P` and a point `y` whose stabilizer is `fiberKernel F E`. Mathlib's
  `fiber_in_connected_component` gives a connected subobject `O ↪ Y` and a point `o` over `y`.
  Then `O` has `P`. Every `σ` fixing `o` fixes `y`, by naturality, and so lies in
  `fiberKernel F E ≤ fiberKernel F X`. So every point of `F.obj X` is the image of `o` under a
  morphism `O ⟶ X`. The coproduct statement, applied to the list of all points of `F.obj X`,
  gives `Z` with `P` and a morphism `Z ⟶ X` that is surjective on fibres. That morphism is an
  epimorphism, so `X` has `P`.
