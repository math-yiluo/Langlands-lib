# Coset counts and indices for a parabolic and a parahoric subgroup

The module `Langlands.BaseChange.ParabolicCosetIndex` computes the constants that appear when the
constant term of the characteristic function of a coset of an open subgroup `J ≤ K = GL_n(𝒪_E)`
is written as a sum over the double cosets `P w J`: the number of cosets `qJ` in `P w J`, its
factorization into a Levi index and a unipotent index, and the volume of `U ∩ wJw⁻¹`. Its
summary statement is `Langlands.BaseChange.ParabolicCosetIndexStatement`, proved by
`Langlands.BaseChange.parabolicCosetIndex`.

## Setting

* For subgroups `H`, `K` of a group, `H.relIndex K` (Mathlib, `Subgroup.relIndex`) is the index
  of `H ∩ K` in `K`, with the value `0` when this index is infinite.
* `General.conjugate J w` (Library, `Langlands.Geometric.General.conjugate`) is the subgroup
  `wJw⁻¹`; its members are the `g` with `w⁻¹ g w ∈ J`.
* For a block shape `B` of `n` and a commutative ring `R`, `B.parabolic R`, `B.leviSubgroup R`
  and `B.unipotentSubgroup R` (Library, `Langlands.Group.GL.Blocks`) are the standard parabolic
  subgroup `P` of `GL_n(R)` with block shape `B`, its block-diagonal subgroup `L` and its
  unipotent radical `U`, all as subgroups of `GL_n(R)`; `B.Levi R = ∏_i GL_{B.size i}(R)` and
  `B.leviEmbedding R` is the block-diagonal embedding, whose range is `L`.
* `BlockDiagonalClosed B S` (from `Langlands.BaseChange.BlockDiagonalCosetConstantTerm`) says
  that `ℓ u ∈ S` with `ℓ` block-diagonal and `u` in the unipotent radical forces `ℓ ∈ S`.
* For a nonarchimedean local field `E`, `standardMaximalCompact E n` is `K = GL_n(𝒪_E)` and
  `standardRadicalHaar E B` is the Haar measure on the unipotent radical giving `U ∩ K` volume
  one (Library, `Langlands.BaseChange.NormalizedParabolicConstantTerm`).

New definition (namespace `Langlands.BaseChange.ParabolicCosetIndex`):

* `leviPart B A hA : A →* GL_n(R)`, for a subgroup `A ≤ P`: the block-diagonal part
  `a ↦ B.leviEmbedding R (B.leviProjection R a)` of the elements of `A`.

## Statement

`ParabolicCosetIndexStatement` (universe `u` of the group, ring or field) asserts:

1. For a group `G`, subgroups `J ≤ K` and `H` of `G` and `w ∈ K`, the set of cosets
   `q ∈ K ⧸ J` whose chosen representative `Quotient.out q` lies in `H w J` has
   `Set.ncard` equal to `(General.conjugate J w).relIndex (H ⊓ K)`, that is,
   `[H ∩ K : H ∩ K ∩ wJw⁻¹]`.
2. For a commutative ring `R`, a block shape `B` and subgroups `H ≤ K` of `GL_n(R)` that are
   both closed under block-diagonal parts,
   `H.relIndex (K ⊓ P) = H.relIndex (K ⊓ L) * H.relIndex (K ⊓ U)`, that is,
   `[K ∩ P : H ∩ P] = [K ∩ L : H ∩ L] [K ∩ U : H ∩ U]`.
3. If moreover subgroups `K_i`, `H_i` of the diagonal blocks satisfy
   `leviEmbedding ℓ ∈ K ↔ ∀ i, ℓ_i ∈ K_i` and `leviEmbedding ℓ ∈ H ↔ ∀ i, ℓ_i ∈ H_i` for all
   `ℓ ∈ B.Levi R`, then `H.relIndex (K ⊓ L) = ∏_i (H_i).relIndex (K_i)`. (No inclusion or
   closure hypothesis is needed here.)
4. For a nonarchimedean local field `E` (any measurable structure on the unipotent radical that
   is Borel) and an open subgroup `H ≤ K = GL_n(𝒪_E)`,
   `[K ∩ U : H ∩ U] · vol{u ∈ U | u ∈ H} = 1` for `standardRadicalHaar E B`.
5. For an open subgroup `J ≤ K` and `w ∈ K` such that `wJw⁻¹` is closed under block-diagonal
   parts, the number of cosets `q ∈ K ⧸ J` with `Quotient.out q ∈ P w J`, times the volume of
   `{u ∈ U | w⁻¹ u w ∈ J}` for `standardRadicalHaar E B`, equals
   `(General.conjugate J w).relIndex (K ⊓ L) = [K ∩ L : L ∩ wJw⁻¹]` (as real numbers).

The module also proves `blockDiagonalClosed_standardMaximalCompact` (`K` is closed under
block-diagonal parts, being cut out by integrality of the entries of `x` and `x⁻¹`),
`Langlands.LocalFactor.SpectralConductor.relIndex_sup_normal` (`[X N : X] = [N : N ∩ X]` for `N` normal) and `index_pi` (the index of a
product of subgroups of a product of groups, indexed by a finite type, is the product of the
indices; Mathlib's `Subgroup.index_pi` covers only a product of copies of one group).

## Proof

*Item 1* (`ncard_setOf_mem_doubleCoset`). With `A = H ∩ K`, the map `a ↦ (a w) J` from `A` to
`K ⧸ J` satisfies `(a w) J = (b w) J` if and only if `w⁻¹ a⁻¹ b w ∈ J`, i.e.
`a⁻¹ b ∈ wJw⁻¹`. It therefore induces an injective map from `A ⧸ (A ∩ wJw⁻¹)` to `K ⧸ J`. Its
range is the set of item 1: `Quotient.out ((a w) J) = a w j` for some `j ∈ J`, and conversely if
`Quotient.out q = h w j` then `h = Quotient.out q · j⁻¹ w⁻¹ ∈ K` (as `J ≤ K` and `w ∈ K`) and
`q = (h w) J`. So the set has as many elements as `A ⧸ (A ∩ wJw⁻¹)`
(`Set.ncard_range_of_injective`).

*Item 2* (`relIndex_parabolic_eq_mul`). Put `A = K ∩ P`, `X = H ∩ A` (as a subgroup of `A`) and
`π = leviPart B A`. If `S` is closed under block-diagonal parts and `g ∈ P ∩ S`, then writing
`g = ℓ u` with `ℓ` the block-diagonal part gives `ℓ ∈ S` (`leviPart_mem_of_closed`). Hence
`π(X) = H ∩ L` and `π(A) = K ∩ L` (`map_leviPart`; the converse inclusions hold because a
block-diagonal element of `H ≤ K` lies in `A` and is its own block-diagonal part), and
`ker π = U ∩ A` (`ker_leviPart`, since the block-diagonal embedding is injective and the
unipotent radical is the kernel of the Levi projection). In the tower `X ≤ X ⊔ ker π ≤ A`
(`Subgroup.relIndex_mul_relIndex`):

* `[A : X ⊔ ker π] = [π(A) : π(X)] = [K ∩ L : H ∩ L]` by `Subgroup.relIndex_map_map`;
* `[X ⊔ ker π : X] = [ker π : ker π ∩ X]` by `Langlands.LocalFactor.SpectralConductor.relIndex_sup_normal`, since `ker π` is normal in
  `A`; transporting along the inclusion of `A` this is `[K ∩ U : H ∩ U]`.

`Langlands.LocalFactor.SpectralConductor.relIndex_sup_normal` uses the inclusion of `N` into `X ⊔ N` to identify the two coset spaces.
The left-coset relations agree on `N`, and every coset has a representative in `N` by normality.

*Item 3* (`relIndex_leviSubgroup_eq_prod`). Pulling back along the injective block-diagonal
embedding, `[K ∩ L : H ∩ L]` is the index of `∏_i H_i` in `∏_i K_i` inside `B.Levi R`
(`Subgroup.relIndex_comap`, `Subgroup.map_comap_eq`). Pulling back further along the inclusion
`∏_i K_i → B.Levi R`, this is the index of `∏_i (H_i ∩ K_i)` in `∏_i K_i`, which is
`∏_i [K_i : H_i ∩ K_i]` by `index_pi` (proved like Mathlib's `Subgroup.index_pi`, from
`QuotientGroup.leftRel_pi` and `Setoid.piQuotientEquiv`).

*Item 4* (`relIndex_mul_standardRadicalHaar_real`). Pull `H` and `K` back to subgroups `V ≤ W`
of the unipotent radical. `H` has finite index in the compact group `K`
(`ParahoricCosetConstantTerm.finite_quotient`), so `V` has finite index in `W`
(`Subgroup.relIndex_comap_ne_zero`), and the Library's `Langlands.Jacquet.relIndex_mul_measure`
gives `[W : V] · vol(V) = vol(W) = 1` (`standardRadicalHaar_radicalCompact`). Finally
`[W : V] = [K ∩ U : H ∩ U]` by `Subgroup.relIndex_comap`, the image of the radical in `GL_n(E)`
being `U`.

*Item 5* (`ncard_mul_standardRadicalHaar_real`). The subgroup `H = wJw⁻¹` is open and contained
in `K`. Item 1 with `H := P` gives the count `[K ∩ P : H ∩ P]`, item 2 (with
`blockDiagonalClosed_standardMaximalCompact`) splits it as `[K ∩ L : H ∩ L][K ∩ U : H ∩ U]`, and
`{u | w⁻¹ u w ∈ J} = {u | u ∈ H}`, so item 4 cancels the second factor against the volume.

## Relation to the source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
fondamental*, Canadian J. Math. 43 (1991), 852–896, IV 3, proof of the lemma (printed
pp. 863 and 865).

In the proof of IV 3 (i) Waldspurger decomposes `K` into the disjoint union of the sets
`(K ∩ U) K_L w I_β` for the minimal representatives `w`, writes the constant term of
`f^{d,e}_α` as a sum over `w` with coefficients `mes[(K ∩ U) K_L w I_β]` (formula (1), printed
p. 863), evaluates each term by formula (5) with the factor `mes(U ∩ Ad(w)(I_β)) mes(I_β)^{-1}`,
and then states without further detail the identity

`mes[(K ∩ U) K_L w I_β] · mes(U ∩ Ad(w)(I_β)) · mes(I_β)^{-1} · ∏_j mes(I_{(a_j)^e}) = 1`

(printed p. 865), the Haar measures giving `K`, `U ∩ K` and each `GL_{λ_j}(𝒪)` volume one. The
module supplies this identity for an arbitrary open `J ≤ K` in place of `I_β` and an arbitrary
`w ∈ K` with `wJw⁻¹` closed under block-diagonal parts: `mes[(K ∩ P) w J] mes(J)^{-1}` is the
number of cosets `qJ` in `(K ∩ P) w J` (item 1), and items 2–5 show that this number times
`mes(U ∩ wJw⁻¹)` is `[K ∩ L : L ∩ wJw⁻¹] = ∏_j [K_j : L_j ∩ wJw⁻¹]`, which equals
`∏_j mes(I_{(a_j)^e})^{-1}` when the block components of `L ∩ wJw⁻¹` are conjugates in `K_j` of
the parahoric subgroups `I_{(a_j)^e}`.

The source works in characteristic zero; the module holds over every nonarchimedean local field,
and items 1–3 hold over any group, respectively any commutative ring.

Not covered by this module: the identification of `L ∩ wJw⁻¹` and `L ∩ w ζ^{sd} J w⁻¹` block by
block for `J = I_β` and the Weyl representatives `w`, the bijection between the tables
satisfying condition (4) and `M(α, μ)`, and the assembly of IV 3 (i).
