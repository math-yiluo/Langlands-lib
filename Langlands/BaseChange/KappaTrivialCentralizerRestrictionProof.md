# Regular elements whose centralizer lies in the kernel of `κ ∘ det` come from `GL_m(E)`: proof

The module `Langlands.BaseChange.KappaTrivialCentralizerRestrictionProof` proves, as the theorem
`Langlands.BaseChange.kappaTrivialCentralizerRestriction`, the proposition
`KappaTrivialCentralizerRestrictionStatement.{u, v}` (module
`Langlands.BaseChange.KappaTrivialCentralizerRestrictionStatement`) at its two universe
parameters: the observation at the end of Henniart–Herb 3.9. Let `F` be a nonarchimedean local
field of characteristic zero, `E/F` a cyclic extension of degree `d` (`IsCyclicAlgebra σ d`) and
`κ : Fˣ →* Circle` with kernel `N_{E/F}(E^×)`. If `γ ∈ GL_n(F)` is regular semisimple and
`κ (det c) = 1` for every `c` in its centralizer, then `d ∣ n`; and for `n = md` and every
`F`-basis `b` of `E` there are `g ∈ GL_{md}(F)` and `h ∈ GL_m(E)` with
`g⁻¹ γ g = restrictionEmbedding b m h`.

## Helper results

The module proves four general lemmas, in the namespace `Langlands.BaseChange`.

- `nonempty_algHom_of_tensor_field`. Let `P/F` be a finite separable extension of nonarchimedean
  local fields (with `Valuation.HasExtension` for their valuations), `K/F` a finite abelian
  extension, `L/P` a finite abelian extension and `q : P ⊗[F] K →ₐ[P] L` surjective. If
  `N_{P/F}(x) ∈ N_{K/F}(K^×)` for every `x ∈ P^×`, then there is an `F`-algebra homomorphism
  `K → P`.

  Proof: `q` restricted to `1 ⊗ K` makes `L` an extension of `K`, and restriction of
  automorphisms gives `ρ : Gal(L/P) → Gal(K/F)`. It is injective: an automorphism of `L` over
  `P` that is trivial on the image of `K` fixes every `q(a ⊗ b) = a · q(1 ⊗ b)`, and `q` is
  surjective. Every element of `Gal(L/P)` is `Art_{L/P}(x)` for some `x ∈ P^×`
  (`Langlands.ClassFieldTheory.Local.Artin.arithmeticFiniteArtin_surjective`), and
  `Langlands.ClassFieldTheory.Local.Artin.restrictNormalHom_arithmeticFiniteArtin_normUnits` gives `ρ(Art_{L/P}(x)) =
  Art_{K/F}(N_{P/F}(x))`, which is `1` by `arithmeticFiniteArtin_eq_one_iff` because
  `N_{P/F}(x)` is a norm from `K`. So `Gal(L/P)` is trivial, `[L : P] = 1`
  (`IsGalois.card_aut_eq_finrank`), the map `P → L` is an isomorphism, and its inverse composed
  with `K → L` is the required homomorphism. This follows the argument of the private lemma
  `norm_mem_iff_of_tensor_field` in the module `Langlands.BaseChange.EllipticNormCriterion`.

- `nonempty_algHom_of_normUnits_mem`. Let `F` be a nonarchimedean local field of characteristic
  zero, `E/F` a cyclic extension (`IsCyclicAlgebra σ d`, `E` finite-dimensional over `F`) and
  `P` a field finite over `F`, in the universe of `F`. If `N_{P/F}(P^×) ⊆ N_{E/F}(E^×)`, then
  `E` embeds in `P` over `F`.

  Proof: `P` is given its structure of a nonarchimedean local field extending that of `F`
  (`Langlands.LocalField.FiniteExtension.normedField`, `valuativeRel`, `isLocalField` and
  `Langlands.ClassFieldTheory.Local.Artin.spectral_hasExtension`); `P/F` is separable in characteristic
  zero. `E/F` is abelian (`IsCyclicAlgebra.isAbelianGalois`) and étale, so
  `P ⊗[F] E` is a cyclic `P`-algebra (`IsCyclicAlgebra.scalarExtension`), and
  `CyclicAlgebraStructure.exists_coordinates` gives a maximal ideal `𝔪` of it whose quotient
  `L` is a cyclic, hence abelian, field extension of `P`. The previous lemma applies to the
  quotient map `P ⊗[F] E → L`.

- `nonempty_algHom_of_norm_mem`. With `F` and `E/F` as above, let `A` be a finite reduced
  commutative `F`-algebra in the universe of `F`. If `N_{A/F}(x) ∈ N_{E/F}(E^×)` for every
  `x ∈ A^×`, then there is an `F`-algebra homomorphism `E → A`.

  Proof: `A` is Artinian and reduced, so `IsArtinianRing.equivPi` identifies it with the product
  of its residue fields `A/I` over the maximal ideals `I`, each finite over `F`. For `x` a unit
  of `A/I`, the unit of `A` with component `x` at `I` and `1` elsewhere has norm
  `N_{(A/I)/F}(x)` (`Algebra.norm_eq_of_algEquiv` and `Langlands.Global.AdelicFunctoriality.norm_pi`), so
  `N_{(A/I)/F}((A/I)^×) ⊆ N_{E/F}(E^×)` and the previous lemma gives `E → A/I`. These maps
  together (`AlgHom.pi`) and the inverse of the product decomposition give `E → A`.

- `exists_basis_leftMulMatrix_root`. If `γ ∈ M_n(F)` has separable characteristic polynomial
  `χ`, there is an `F`-basis `B` of `F[X]/(χ)` (`AdjoinRoot γ.charpoly`) in which the matrix of
  multiplication by the root is `γ`.

  Proof: `regularCyclicBasis` gives a cyclic vector `v`: the matrix `cyclicBasisMatrix γ v` with
  columns `γ^j v` (`j < n`) is invertible. By Cayley–Hamilton (`Matrix.aeval_self_charpoly`),
  `X ↦ γ` defines an `F`-algebra map `f : F[X]/(χ) → M_n(F)` (`Ideal.Quotient.liftₐ`). The
  `F`-linear map `Φ(a) = f(a) v` is surjective, since every vector is a combination of the
  `γ^j v`, hence bijective because both sides have dimension `n` (`AdjoinRoot.powerBasis'`,
  `Matrix.charpoly_natDegree_eq_dim`). `B` is the image of the standard basis under `Φ⁻¹`; the
  `j`-th column of the matrix of multiplication by the root is `Φ(root · Φ⁻¹(e_j)) = γ e_j`.

## The proof

The proof of `kappaTrivialCentralizerRestriction` first shows, for every `n` and every
regular semisimple `γ ∈ GL_n(F)` with `κ (det c) = 1` on its centralizer, that with
`A = F[X]/(χ_γ)` there is a basis `B` as in `exists_basis_leftMulMatrix_root` and an
`F`-algebra homomorphism `E → A`.

- `A` is finite over `F` (it has the basis `B`) and reduced: if `χ_γ` divides `g^k`, it divides
  `g`, because a separable polynomial is squarefree (`Squarefree.dvd_pow_iff_dvd`).
- For a unit `x` of `A`, the matrix `c` of multiplication by `x` in `B` is invertible and
  commutes with `γ`, the matrix of multiplication by the root, since `A` is commutative; so `c`
  lies in `glCentralizer γ` (`glCentralizer_eq_centralizer`). Its determinant is `N_{A/F}(x)`
  (`Algebra.norm_eq_matrix_det`). The hypothesis gives `κ (N_{A/F}(x)) = 1`, so `N_{A/F}(x)`
  lies in `ker κ = N_{E/F}(E^×)`, and `nonempty_algHom_of_norm_mem` gives `E → A`.

**Part 1.** The homomorphism `E → A` makes `A` an `E`-vector space, and
`Module.finrank_mul_finrank` gives `n = dim_F A = d · dim_E A`, so `d ∣ n`.

**Part 2.** For `n = md`, the same equation and `d > 0` (`IsCyclicAlgebra.pos`) give
`dim_E A = m`. Choose an `E`-basis `e` of `A` indexed by `Fin m` and let `bt` be the `F`-basis
`b.smulTower' e` reindexed by `finProdFinEquiv`. The root of `χ_γ` is a unit of `A`, because
its multiplication matrix `γ` is invertible (`Algebra.lmul_isUnit_iff`, `isUnit_map_iff`). Let
`h ∈ GL_m(E)` be the matrix of multiplication by the root in `e`, and `g ∈ GL_{md}(F)` the
change-of-basis matrix `B.toMatrix bt`, with inverse `bt.toMatrix B`. Then `g⁻¹ γ g` is the
matrix of multiplication by the root in `bt`
(`basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix`). Multiplication by the root over
`F` is the restriction of scalars of multiplication by the root over `E`, and
`LinearMap.restrictScalars_toMatrix` computes its matrix in `b.smulTower' e` as the block matrix
whose blocks are the matrices in `b` of multiplication by the entries of `h`. After reindexing
by `finProdFinEquiv` this is `restrictionMatrixAlgHom b m h`, the value of
`restrictionEmbedding b m h`.

## Sources and correspondence

- Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-Archimedean fields)*, Duke
  Math. J. 78 (1995), `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`, end of 3.9, printed
  pp. 143–144 (PDF pages 13–14): for `γ` regular with centralizer in the kernel of `κ`, `γ` is
  conjugate to an element of `H = GL_m(E)` embedded in `GL_n(F)`.

The proof follows the argument recorded in the statement's page: `F[γ]` is a product of fields
`F_i`, the centralizer of `γ` is `F[γ]^×`, `det` on it is the norm, and local class field
theory turns `N_{F_i/F}(F_i^×) ⊆ N_{E/F}(E^×)` into embeddings `E → F_i`. The Lean proof
realises `F[γ]` as `F[X]/(χ_γ)` with `γ` acting as multiplication by the root, and it obtains
the embeddings from the compatibility of the Artin maps with norms and the surjectivity of the
Artin map, applied to a field quotient of `F_i ⊗[F] E`, rather than from the inclusion-reversing
correspondence between abelian extensions and norm groups.
