# A supercuspidal general linear factor of `i_P ∘ r_P` on a product group

`productPullbackExternal c ρ σ` is the smooth representation `(ρ ⊠ σ) ∘ c` of a group `M`
obtained by pulling back the smooth external tensor `Plancherel.binaryExternalObject ρ σ` of
`GL_n(E) × H` along a topological group isomorphism `c : M ≃ₜ* GL_n(E) × H`.

`SupercuspidalFactorInductionJacquetStatement` is a proposition; this file states it and does
not prove it. Its data, all at one universe `u`, are:

* a nonarchimedean local field `E` (`IsNonarchimedeanLocalField`);
* a locally compact, Hausdorff, second-countable nonarchimedean group `M`, a topological group
  `H`, an integer `n` and a topological group isomorphism `c : M ≃ₜ* GL_n(E) × H`;
* subgroups `P`, `L`, `U` of `M` with `IsSemidirectDecomposition P L U`, `U` closed and the
  coset space `P \ M` (`Induction.LeftQuotient P`) compact;
* a block shape `B` of `n`, an element `g ∈ GL_n(E)` and subgroups `Q`, `N`, `V` of `H` such that
  `c` carries `P`, `L` and `U` onto the products `gQ_Bg⁻¹ × Q`, `gL_Bg⁻¹ × N` and
  `gU_Bg⁻¹ × V`, where `Q_B = B.parabolic E` is the standard upper block parabolic subgroup,
  `L_B = B.leviSubgroup E` its block diagonal Levi subgroup, and `gU_Bg⁻¹ =
  B.conjugateUnipotent g` the conjugate of its unipotent radical. The one-block shape gives
  `Q_B = GL_n(E)`.

For every irreducible admissible smooth representation `Y` of `M` (carrier universe
`max u v`), every irreducible representation `ρ` of `GL_n(E)` that is supercuspidal in the
sense of `GeneralLinear.IsSupercuspidal` (admissible, with vanishing Jacquet modules along all
conjugates of proper standard block parabolics), and every smooth representation `σ` of `H`
such that `(ρ ⊠ σ) ∘ c` is irreducible: if `(ρ ⊠ σ) ∘ c` is a subquotient
(`SmoothRep.IsSubquotient`, an actual subrepresentation, a quotient of it, and an
isomorphism) of `(inductionJacquetFunctor h hU).obj Y`, the normalized parabolic induction of
the normalized Jacquet module `i_P (r_P Y)`, then `Y ≅ (ρ ⊠ σ') ∘ c` for some smooth
representation `σ'` of `H`.

The irreducibility of `(ρ ⊠ σ) ∘ c` excludes `σ = 0`: the zero representation is a
subquotient of every representation, so without it the conclusion would be claimed for every
`Y`.

## Mathematical origin

The statement is derived for the reflection of supercuspidal Jacquet exponents under the
Aubert involution in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, proof of Lemma 7.2.3 and
Lemma C.2.3 (PDF p. 168): there, an irreducible constituent of a Jacquet module along a maximal Levi
`GL_n(E) × H` whose general linear factor is supercuspidal must already be of the form
`ρ ⊠ σ'` before the terms `i_P ∘ r_P` of the alternating sum are applied. It combines three
standard facts.

1. An irreducible admissible representation of a product of two locally compact totally
   disconnected groups is an external tensor product `Y₁ ⊠ Y₂` of irreducible admissible
   representations, unique up to isomorphism (Flath, *Decomposition of representations into
   tensor products*, Proc. Sympos. Pure Math. 33, part 1 (1979), Theorem 1 (1.2), p. 179). Here `H` is
   homeomorphic to the closed subgroup `c⁻¹(1 × H)` of `M`, so it is locally compact,
   Hausdorff, second countable and totally disconnected.
2. On a product parabolic, normalized Jacquet modules and normalized induction are external
   tensor products of the factor functors, so `i_P r_P Y ≅ (i_{gQ_Bg⁻¹} r_{gQ_Bg⁻¹} Y₁) ⊠
   (i_Q r_Q Y₂)`, and an irreducible subquotient `ρ ⊠ σ` with `σ ≠ 0` has its general linear
   factor `ρ` among the irreducible subquotients of the first factor.
3. An irreducible supercuspidal representation of `GL_n(E)` is not a subquotient of a
   representation parabolically induced from a proper parabolic subgroup (Jacquet's theorem
   that supercuspidal representations split off, with Frobenius reciprocity; see
   Bernstein–Zelevinsky, *Induced representations of reductive p-adic groups. I*, Ann. Sci.
   École Norm. Sup. 10 (1977), and Casselman's notes *Introduction to the theory of admissible
   representations of p-adic reductive groups*). Hence the block shape is the one-block shape,
   the first factor is `Y₁` itself, `ρ ≅ Y₁`, and `σ' = Y₂` works.

The Lean statement imposes no condition on `H` beyond being a topological group; its
topological properties follow from those of `M` through `c`. No unitarity, central character
or finite length hypothesis on `σ` or on `i_P r_P Y` is imposed.
