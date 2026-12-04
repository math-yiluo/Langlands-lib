# Global sections of the sheafified singular cochains

`SingularCochainGlobalSectionsStatement` says that for every paracompact Hausdorff space
`X : TopCat.{u}`, every commutative ring `R : Type u` and every `R`-module `M`, the map

`globalComparison R M X : complex R M (⊤ : Opens X) ⟶ Γ(X, sheafComplex R M X)`

is a quasi-isomorphism. Here `complex R M (⊤ : Opens X)` is the complex of `M`-valued singular
cochains of `X`, viewed as its open subspace `⊤`. The target is the complex of global sections of
the degreewise sheafification of the singular cochain presheaves, and the map is the canonical map
of a presheaf to its sheafification evaluated at `⊤`. All are defined in
`Langlands.Cohomology.SingularCochainSheaf.Basic`.

This is step (iv) of the classical comparison, Petersen, *A remark on singular cohomology and
sheaf cohomology* (arXiv:2102.06927v3), §1.4–1.5 (PDF pp. 1–2). The presheaves of singular cochains
satisfy the gluing axiom without uniqueness. On a paracompact Hausdorff space this makes the map
onto in every degree, by Bredon, *Sheaf Theory*, Ch. I, Theorem 6.2, as cited by Petersen. Its
kernel consists of the locally zero cochains: those that vanish on all simplices small with
respect to some open cover. This kernel is the filtered union, over open covers `𝒰`, of the
kernels of the restrictions to `𝒰`-small cochains. Each of those kernels is acyclic by the
theorem of small simplices (Spanier, *Algebraic Topology*, Ch. 4, Sect. 4, Theorem 14, as cited
by Petersen), so the map is a quasi-isomorphism.
