# The image of the local monodromy above a Kummer and constant-extension level

Katz (1986), Main Theorem (1.4.1), p. 76, asserts that restriction to the punctured
neighbourhood of infinity is an equivalence from special coverings of `𝔾_m` to coverings of that
punctured neighbourhood; its proof, pp. 77–79, reduces to Proposition (1.4.2), p. 79, the
comparison of the coverings with `p`-group monodromy of `Spec R[T]` and `Spec R((T⁻¹))`, after an
inverse image under an `N`-th power map and an extension of constants. The module
`Langlands.Correspondence.Laumon.KummerLevelImage` proves, in terms of fundamental groups, the
surjectivity that this reduction gives above such an inverse image.

Notation: `k` is a finite field of characteristic `p = ringChar k`, `k'` a finite separable
extension, `n ≥ 1` an integer with `(n : k') ≠ 0`, `e` an end,
`q = kummerConstantMap k k' n e : gmOpen k' ⟶ gmOpen k`
(`Langlands.Correspondence.Laumon.KummerConstantMap`), `Λ = LaurentSeries k'`,
`x̄ = laurentPoint k' : Spec Λ̄ ⟶ Spec Λ` with `Λ̄ = AlgebraicClosure Λ`,
`loc = laurentLoc k' : Spec Λ ⟶ gmOpen k'`, `y = x̄ ≫ loc`,
`jG = gmToSpecPolynomial k' : gmOpen k' ⟶ Spec k'[X]`
(`Langlands.Correspondence.Laumon.ExtendOverOrigin`), `Ω̄ = AlgebraicClosure (endGenericClosure k)`
and `ψ = endClosureLaurentMap k k' n : Ω̄ →+* Λ̄`, the chosen extension of the homomorphism
`endKummerMap k k' n` from the end field to `Λ`. The relation `ActRel ψ b b'` between
automorphisms of the fibre functors at a geometric point and at its composite with `Spec ψ` is
that of `Langlands.Correspondence.Laumon.FiberAutomorphismTransport`, and
`fiberKernel F X` is the group of automorphisms of `F` acting trivially on `F.obj X`.

The proofs are derived from the statements cited; they follow Katz's reduction in outline and no
source in detail.

## Statements

- `eq_specMap_id_comp`: for geometric points `s = s'` with values in the same field `Ω`,
  `s' = Spec (RingHom.id Ω) ≫ s`.
- `exists_pullbackPathHom_artinSchreierLaurent_mem_fiberKernel`: let `p` be a prime, `R` a
  commutative ring in `Type u` with `(p : R) = 0` and connected spectrum, `x` a geometric point
  of `Spec R((T⁻¹))` with values in a separably closed field in `Type u`,
  `f = Spec (artinSchreierLaurentHom R)` and `Z` a finite étale cover of `Spec R[X]` with
  `p`-group monodromy at `x ≫ f`. For every automorphism `τ` of the fibre functor at `x ≫ f`
  there is an automorphism `g` of the fibre functor at `x` with
  `τ⁻¹ * pullbackPathHom f x g ∈ fiberKernel (fiber (x ≫ f)) Z`.
- `laurentLoc_comp_gmToSpecPolynomial`: for a field `k'`,
  `loc ≫ jG = Spec (artinSchreierLaurentHom k')`.
- `exists_pullbackPathHom_laurentLoc_mem_fiberKernel`: let `p` be a prime, `k'` a field with
  `(p : k') = 0` and `Z` a finite étale cover of `Spec k'[X]` with `p`-group monodromy at
  `y ≫ jG`. For every automorphism `h` of the fibre functor at `y` there is an automorphism `g`
  of the fibre functor at `x̄` with
  `h⁻¹ * pullbackPathHom loc x̄ g ∈ fiberKernel (fiber y) (jG^* Z)`.
- `artinSchreierCoverComparison`: the statement `ArtinSchreierCoverComparisonStatement`
  (`Langlands.Correspondence.Laumon.ProPCoverComparison`) follows from the theorem in `ProPCoverComparisonProof`.

For the next three statements `k`, `k'` are fields with an algebra structure of `k'` over `k`,
`n ≥ 1` (instance `NeZero n`), `e` is an end, `Sj` is `Spec` of `endKummerMap k k' n`, and `φ`
is `fieldGaloisToAut (endField k) (endGenericClosure k)`, the action of the Galois group of the
end field on the fibre functor of `Spec (endField k)` at `fieldGeometricPoint`.

- `exists_actRel_fieldGaloisToAut_pullbackPathHom`: every automorphism `g` of the fibre functor
  at `x̄` admits `σ` in the Galois group of `endGenericClosure k` over `endField k` with
  `ActRel ψ (φ σ) (pullbackPathHom Sj x̄ g)`.
- `actRel_gmLocalMonodromy_of_actRel_fieldGaloisToAut`: if `ActRel ψ (φ σ) (pullbackPathHom Sj x̄ g)`,
  then `ActRel ψ (gmLocalMonodromy k e σ) (pullbackPathHom q y (pullbackPathHom loc x̄ g))`.
- `exists_actRel_gmLocalMonodromy_pullbackPathHom_laurentLoc`: every automorphism `g` of the
  fibre functor at `x̄` admits `σ` with
  `ActRel ψ (gmLocalMonodromy k e σ) (pullbackPathHom q y (pullbackPathHom loc x̄ g))`.
- `exists_gmLocalMonodromy_of_actRel_pullbackPathHom`: with the notation above (instances
  `Finite k`, `Module.Finite k k'`, `Algebra.IsSeparable k k'`, `NeZero n`, `NeZero (n : k')`),
  let `E` be a finite étale cover of `gmOpen k`, tame at `e.opposite`, such that `q^* E` has
  `p`-group monodromy at `y`. For every automorphism `h` of the fibre functor at `y` there is
  `σ` in the Galois group of the end field such that, for every automorphism `g` of the fibre
  functor at `gmEndPoint k e` with `ActRel ψ g (pullbackPathHom q y h)`,
  `g⁻¹ * gmLocalMonodromy k e σ ∈ fiberKernel (fiber (gmEndPoint k e)) E`.

## Proofs

- `artinSchreierCoverComparison`: the Library proves the four inputs of
  `artinSchreierCoverComparison_of_comparisons`
  (`Langlands.Correspondence.Laumon.ProPCoverComparisonReduction`):
  `affineEtaleFundamentalGroupCohomology`, `freeProPComparison`, `affineArtinSchreierCohomology`
  and `artinSchreierLaurentPolynomial`.
- `exists_pullbackPathHom_artinSchreierLaurent_mem_fiberKernel`: by the first clause of
  `ArtinSchreierCoverComparisonStatement`, `pullbackPathHom f x` induces a bijection of maximal
  pro-`p` quotients; so there is `g` such that `pullbackPathHom f x g` and `τ` have the same
  class in the maximal pro-`p` quotient of `Aut (fiber (x ≫ f))`, and two such elements act in
  the same way on the fibre of a cover with `p`-group monodromy (`smul_eq_of_mk_eq`,
  `Langlands.Correspondence.Laumon.ProPCoverEquivalence`).
- `laurentLoc_comp_gmToSpecPolynomial`: this is `laurentLoc_ι_isoSpecPolynomial_hom`.
- `exists_pullbackPathHom_laurentLoc_mem_fiberKernel`: the geometric points `y ≫ jG` and
  `x̄ ≫ f` of `Spec k'[X]` are equal, `f = Spec (artinSchreierLaurentHom k')`. Transport
  `τ = pullbackPathHom jG y h` to an automorphism `τ'` of the fibre functor at `x̄ ≫ f`
  (`ActRel.exists_of_eq`), and take `g` as in the previous statement for `τ'`; `Z` has `p`-group
  monodromy at `x̄ ≫ f` by `hasPGroupMonodromy_of_hasPGroupMonodromy`
  (`Langlands.Correspondence.Laumon.TameExtendOverOrigin`). The automorphisms
  `pullbackPathHom jG y (pullbackPathHom loc x̄ g)` and `pullbackPathHom f x̄ g` are related
  along the identity (`actRel_pullbackPathHom_comp`, `actRel_pullbackPathHom_of_eq`), so
  `τ⁻¹ * pullbackPathHom jG y (pullbackPathHom loc x̄ g)` acts trivially on the fibre of `Z`
  (`ActRel.mem_fiberKernel_iff`), and `mem_fiberKernel_pullback_iff` concludes.
- `exists_actRel_fieldGaloisToAut_pullbackPathHom`: the point `x̄ ≫ Sj` is `Spec ψ` followed by
  `fieldGeometricPoint (endField k) (endGenericClosure k)`
  (`laurentPoint_comp_specMap_endKummerMap`), so `pullbackPathHom Sj x̄ g` is related along `ψ`
  to an automorphism `b` of the fibre functor at the latter point (`ActRel.exists_left`), and
  `b = φ σ` for some `σ`, as `φ` is bijective (`fieldGaloisToAut_isHomeomorph`).
- `actRel_gmLocalMonodromy_of_actRel_fieldGaloisToAut`: write `pe = puncturedEndToGm k e`.
  Applying `pullbackPathHom pe` (`ActRel.pullbackPathHom`) relates `gmLocalMonodromy k e σ` to
  `pullbackPathHom pe (x̄ ≫ Sj) (pullbackPathHom Sj x̄ g)`, which is related along the identity
  to `pullbackPathHom (Sj ≫ pe) x̄ g`, to `pullbackPathHom (loc ≫ q) x̄ g` (as
  `loc ≫ q = Sj ≫ pe`, `laurentLoc_comp_kummerConstantMap`) and to
  `pullbackPathHom q y (pullbackPathHom loc x̄ g)`.
- `exists_actRel_gmLocalMonodromy_pullbackPathHom_laurentLoc`: the two previous statements.
- `exists_gmLocalMonodromy_of_actRel_pullbackPathHom`: by
  `exists_hasPGroupMonodromy_fiberKernel_pullback_eq` there is a cover `Z` of `Spec k'[X]` with
  `p`-group monodromy at `y ≫ jG` such that `jG^* Z` and `q^* E` have the same fibre kernel at
  `y`. Take `g₁` for `Z` and `h` as in `exists_pullbackPathHom_laurentLoc_mem_fiberKernel`; then
  `(pullbackPathHom q y h)⁻¹ * pullbackPathHom q y (pullbackPathHom loc x̄ g₁)` acts trivially
  on the fibre of `E` at `y ≫ q` (`mem_fiberKernel_pullback_iff`). Take `σ` for `g₁` as in the
  previous statement. If `g` is related to `pullbackPathHom q y h` along `ψ`, then
  `g⁻¹ * gmLocalMonodromy k e σ` is related to the element just considered (`ActRel.inv`,
  `ActRel.mul`), and `ActRel.mem_fiberKernel_iff` applies because
  `y ≫ q = Spec ψ ≫ gmEndPoint k e` (`laurentPoint_comp_laurentLoc_comp_kummerConstantMap`).
