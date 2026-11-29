# Kernels of fibre actions in a Galois category

Let `C` be a Galois category with fibre functor `F : C ⥤ FintypeCat`. For an object `X`, the
subgroup `fiberKernel F X` of `Aut F`
(`Langlands.CategoryTheory.Galois.FiberActionKernel`) is the kernel of the action of `Aut F` on
the fibre `F.obj X`. The module `Langlands.CategoryTheory.Galois.FiberKernels` collects the
general facts about these kernels that are used to compare covers through their monodromy: they
are open, every open normal subgroup coming from a finite quotient is such a kernel, inclusions
between kernels do not depend on the fibre functor, and a compactness argument replaces a family
of objects by a single one. These are forms of the Galois correspondence between `C` and finite
continuous `Aut F`-sets (Mathlib's `CategoryTheory.PreGaloisCategory.functorToContAction`;
Stacks Project, Section 0BMQ).

## Statements

In the first two groups `C` is a pre-Galois category and `F` a fibre functor, except where noted.

- `fiberKernel_coprod`: `fiberKernel F (X ⨿ Y) = fiberKernel F X ⊓ fiberKernel F Y`.
- `fiberKernel_eq_top_of_isInitial`: for an initial object `I`, `fiberKernel F I = ⊤`.
- `isOpen_fiberKernel`, `isClosed_fiberKernel`: for any category `C`, any functor
  `F : C ⥤ FintypeCat` and any object `X`, the subgroup `fiberKernel F X` is open and closed in
  `Aut F`.
- `exists_fiberKernel_eq_comap`: let `C` be a Galois category, `Q` a finite group in the universe
  of the fibres, `q : Aut F →* Q` a homomorphism whose kernel is open, and `N` a normal subgroup
  of `Q`. There is an object `X` with `fiberKernel F X = N.comap q`.
- `fiberKernel_le_of_fiberKernel_le`: let `C` be a Galois category and `F`, `F'` two fibre
  functors with values in the same universe. If `fiberKernel F E ≤ fiberKernel F X`, then
  `fiberKernel F' E ≤ fiberKernel F' X`.
- `listCoprod`: the coproduct of a list of objects, defined by recursion from the initial object
  `⊥_ C` and binary coproducts.
- `mem_fiberKernel_listCoprod_iff`: `σ ∈ fiberKernel F (listCoprod l)` exactly when
  `σ ∈ fiberKernel F X` for every member `X` of `l`.
- `listCoprod_mem`: a property of objects that holds for `⊥_ C` and is inherited by binary
  coproducts holds for `listCoprod l` when it holds for every member of `l`.
- `exists_fiberKernel_comap_subset`: let `G` be a compact topological space with a group
  structure and `ψ : G →* Aut F` a homomorphism such that the preimage of `fiberKernel F X` is
  closed for every `X`. Let `P` be a property of objects holding for `⊥_ C` and inherited by
  binary coproducts, and `W` an open subset of `G`. If every `g` with `ψ g ∈ fiberKernel F X` for
  all `X` with `P` lies in `W`, then there is one object `X` with `P` such that every `g` with
  `ψ g ∈ fiberKernel F X` lies in `W`.

## Proofs

- `fiberKernel_coprod`: one inclusion is `fiberKernel_coprod_le`
  (`Langlands.CategoryTheory.Galois.RestrictionComparison`); the other is
  `fiberKernel_inf_le_of_epi_coprodDesc` applied to the two coprojections, whose induced morphism
  `coprod.desc coprod.inl coprod.inr` is the identity.
- `fiberKernel_eq_top_of_isInitial`: the fibre of an initial object is empty
  (`initial_iff_fiber_empty`).
- `isOpen_fiberKernel`: the kernel is the intersection of the stabilizers of the finitely many
  points of the fibre, and stabilizers are open because the action of `Aut F` on the discrete
  fibre is continuous. An open subgroup is closed.
- `exists_fiberKernel_eq_comap`: let `Aut F` act on the finite set `Q ⧸ N` by left
  multiplication through `q`. The open subgroup `q.ker` acts trivially, so the action is
  continuous (`Action.trivialOnSet_le_isContinuous`). As `functorToContAction F` is essentially
  surjective, there is an object `X` whose fibre is isomorphic to `Q ⧸ N` as an `Aut F`-set. An
  element `σ` fixes the class of `1` exactly when `q σ ∈ N`; as `N` is normal, it then fixes
  every class.
- `fiberKernel_le_of_fiberKernel_le`: apply `mem_of_fiberKernel_le`
  (`Langlands.CategoryTheory.Galois.KernelGeneration`), for the fibre functor `F`, to the
  property `Y ↦ fiberKernel F' E ≤ fiberKernel F' Y`. It holds for `E`, for the terminal and the
  initial object (their kernels are `⊤`), and is inherited by binary products and coproducts,
  subobjects and quotients, by `fiberKernel_inf_le_of_mono_prodLift`, `fiberKernel_coprod` and
  `fiberKernel_inf_le_of_epi_coprodDesc` at `F'`.
- `mem_fiberKernel_listCoprod_iff` and `listCoprod_mem`: induction on the list, with
  `fiberKernel_eq_top_of_isInitial` and `fiberKernel_coprod`.
- `exists_fiberKernel_comap_subset`: the complement of `W` is compact and does not meet the
  intersection of the closed sets `ψ⁻¹(fiberKernel F X)`, `X` with `P`. By
  `IsCompact.elim_finite_subfamily_closed` it does not meet the intersection of finitely many of
  them. The coproduct `listCoprod` of the corresponding objects has `P` by `listCoprod_mem`, and
  its kernel is the intersection of theirs by `mem_fiberKernel_listCoprod_iff`.
