# Acyclicity of the sheafified singular cochains

`SingularCochainSheafAcyclicStatement` says that for every paracompact Hausdorff space
`X : TopCat.{u}` (Mathlib's `T2Space` and `ParacompactSpace`), every commutative ring `R : Type u`,
every `R`-module `M` and all `k q : ℕ`, the ordinary sheaf cohomology
`TopologicalDerivedSections.ordinaryCohomology X R (q + 1)` of the degree-`k` term of
`sheafComplex R M X` is zero. The sheaf `sheafComplex R M X` is the degreewise sheafification of
the presheaves of `M`-valued singular cochains, defined in
`Langlands.Cohomology.SingularCochainSheaf.Basic`. Ordinary cohomology is the right derived
functor of global sections on the category of sheaves of `R`-modules on the open-set site.

This is step (iii) of the classical comparison, Petersen, *A remark on singular cohomology and
sheaf cohomology* (arXiv:2102.06927v3), §1.4–1.5 (PDF pp. 1–2). Petersen gives the reason: the
presheaf of `R`-valued singular `0`-cochains is already a flasque sheaf of rings, namely all
functions `U → R`. Every presheaf of `M`-valued singular `k`-cochains is a module over it, by
`(f · φ)(σ) = f(σ(e₀)) φ(σ)` with `e₀` the first vertex. This module structure passes to the
sheafification. On a paracompact Hausdorff space, flasque sheaves are soft, modules over soft
sheaves of rings are fine, and fine sheaves are acyclic. Petersen cites Bredon, *Sheaf Theory*,
Ch. II, §9 for these facts.

A direct argument is also possible. Take a locally finite open cover `(Uᵢ)` and a shrinking
`(Vᵢ)` with `closure Vᵢ ⊆ Uᵢ` that still covers. Well-order the index set and assign each point to
the first `Vᵢ` containing it. The characteristic functions of the resulting disjoint sets
`Aᵢ = Vᵢ \ ⋃_{j < i} Vⱼ` sum to `1`, and each vanishes outside `closure Vᵢ ⊆ Uᵢ`. So they form a
locally finite partition of unity subordinate to `(Uᵢ)` in the sheaf of all functions. With such
partitions, global sections lift along surjections of module sheaves over the sheaf of all
functions. Dimension shifting along the flasque Godement embedding then gives the vanishing.
