# Finitely many irreducible summands of fixed level and archimedean type on a compact `[G]`

Module `Langlands.Global.CompactQuotientFixedLevelFinitenessStatement`, namespace
`Langlands.Global.RestrictionSplitCentre`. It states one proposition,
`CompactQuotientFixedLevelFinitenessStatement`, and contains no proof.

In words: on a compact automorphic quotient `[G]`, for a fixed open level `L` of the finite
adelic group and a fixed irreducible representation `σ` of the archimedean group, only finitely
many members of an orthogonal family of irreducible closed invariant subspaces of `L²([G])`
contain a nonzero `L`-fixed vector and an isometric equivariant copy of `σ`. It is an analogue,
for the canonical quotient of a group with compact `[G]`, of the fixed-level finiteness of
Deligne–Kazhdan–Vignéras (DKV) 1984, Appendix 2, which works with the full adelic centre and a
fixed central character.

## Library notation

* `F : Type` is a number field and `G : GroupScheme (Spec (CommRingCat.of F))` an affine group
  scheme over `F` (`[IsAffine G.X.left]`), locally of finite type, with
  `hG : IsConnectedReductive G`.
* `RestrictionSplitCentre.CanonicalQuotient F G` is the canonical quotient
  `[G] = A_G G(F) \ G(𝔸_F)`, where `A_G` is the group of positive real points of the chosen
  split component of `Res_{F/ℚ} G` (module `Langlands.Global.AdelicRestrictionSplitCentreCanonical`).
  `L²([G])` is `Lp ℂ 2 (canonicalMeasure F G)`, and
  `canonicalL2RightAction F G centralSplitTorusCharacter hG` is the right regular
  representation `R` of `G(𝔸_F) = AdelicGroupPoints F G` on it; `centralSplitTorusCharacter` is
  the Library's proof of `CentralSplitTorusCharacterStatement`.
* `FiniteAdelicGroupPoints F G` is `G(𝔸_{F,f})` and `InfiniteAdelicGroupPoints F G` is
  `G(F_∞)`. `AdelicGroupPoints.ofFinite F G` and `AdelicGroupPoints.ofInfinite F G` include them
  into `G(𝔸_F)`, with the other component `1` (module `Langlands.Global.AdelicGroupProduct`).
* `Langlands.Analysis.IsIrreducibleSubrepresentation ρ V` says that `V` is a nonzero closed
  `ρ`-invariant subspace whose only closed `ρ`-invariant subspaces are `0` and `V`.
* `OrthogonalFamily ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ)` (Mathlib) says that the
  subspaces `P i` are pairwise orthogonal.

## The statement

`CompactQuotientFixedLevelFinitenessStatement` is the following proposition. Let

* `F`, `G`, `hG` be as above, with `CompactSpace (CanonicalQuotient F G)`;
* `L : Subgroup (FiniteAdelicGroupPoints F G)` with `IsOpen (L : Set _)`;
* `H` a complex Hilbert space (`[NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]`) and `σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H` with
  `IsIrreducibleSubrepresentation σ ⊤`;
* `I : Type` and `P : I → Submodule ℂ L²([G])` with `IsIrreducibleSubrepresentation R (P i)`
  for every `i`, forming an orthogonal family.

Then the set of `i` such that

1. `P i` contains a nonzero `x` with `R (ofFinite F G b) x = x` for all `b ∈ L`, and
2. there is a linear isometry `f : H →ₗᵢ[ℂ] L²([G])` with values in `P i` and
   `f (σ g x) = R (ofInfinite F G g) (f x)` for all `g ∈ G(F_∞)` and `x ∈ H`,

is finite.

`σ` is only a linear action on `H`, with no unitarity or continuity hypothesis. If some `i`
satisfies (2), then `σ` is unitary and strongly continuous, since an isometry intertwines it
with the restriction of `R`, which is unitary and strongly continuous. If no `i` satisfies (2),
the set is empty.

## Why the statement is true

The argument follows the pattern of DKV Appendix 2 (finitely many arithmetic quotients of
`G(F_∞)` at a fixed level, each with finite multiplicities), but each step is justified directly
for the canonical quotient; see the comparison below.

1. **Compact level.** `G(𝔸_{F,f})` has a basis of neighbourhoods of `1` formed by compact open
   subgroups, so `L` contains a compact open subgroup `K`. A vector fixed by `L` is fixed by
   `K`, so it suffices to bound the set for `K` in place of `L`.
2. **Finitely many archimedean slices.** The subgroup `G(F_∞) K` is open in `G(𝔸_F)`, so its
   orbits on `[G]` under right translation are open. They are pairwise disjoint and cover the
   compact space `[G]`, so there are finitely many, the orbits `O_c` of the points `c` of a
   finite set `C ⊆ G(𝔸_{F,f})` (each `c` included in `G(𝔸_F)` with archimedean component `1`).
   Each `O_c` is open and closed in `[G]`.
3. **Arithmetic subgroups.** For `c ∈ C` let `Γ_c ⊆ G(F_∞)` be the projection of
   `G(F) ∩ (G(F_∞) × c K c⁻¹)`, where `G(F)` is embedded diagonally. The diagonal `G(F)` is
   discrete and closed in `G(𝔸_F)`, so its intersection with `G(F_∞) × c K c⁻¹` is discrete and
   closed. Since `c K c⁻¹` is compact, the projection `G(F_∞) × c K c⁻¹ → G(F_∞)` is proper, so
   `Γ_c` is discrete and closed in `G(F_∞)`. The points `(x, c)` and `(x', c)` of `[G]` have the
   same image in `O_c / K` exactly when `x' ∈ A_G Γ_c x`, since `A_G` is central and lies in
   `G(F_∞)`. Hence `x ↦ (x, c)` induces a `G(F_∞)`-equivariant homeomorphism from
   `H_c \ G(F_∞)`, with `H_c = A_G Γ_c`, onto `O_c / K`. The space `O_c / K` is compact, since
   `O_c` is closed in `[G]`, and Hausdorff, since `K` is compact; so `H_c`, the stabilizer of a
   point, is a closed subgroup with compact quotient `H_c \ G(F_∞)`.
4. **The `K`-fixed space.** A `K`-invariant function on `[G]` is a function on
   `[G] / K = ⊔_{c ∈ C} O_c / K`. So `f ↦ (x ↦ f(x c))_{c ∈ C}` identifies `L²([G])^K` with
   `⊕_{c ∈ C} L²(H_c \ G(F_∞), ν_c)`, equivariantly for the right translations by `G(F_∞)`. Here
   `ν_c` is the image of the canonical measure restricted to `O_c`, a finite
   `G(F_∞)`-invariant Radon measure on `H_c \ G(F_∞)`, hence a positive multiple of the quotient
   measure attached to Haar measures on `G(F_∞)` and `H_c` (uniqueness of invariant measures on
   a homogeneous space).
5. **Finite multiplicity.** The Library theorem
   `Langlands.QuotientIntegration.compactQuotientDiscreteDecomposition` (module
   `Langlands.Analysis.Local.CompactQuotientDiscreteDecompositionProof`, proving
   `CompactQuotientDiscreteDecompositionStatement`) applies to the second countable locally
   compact group `G(F_∞)`, the closed subgroup `H_c` with compact quotient, the quotient measure
   and the right translations. It gives a Hilbert sum decomposition of `L²(H_c \ G(F_∞))` into
   irreducible closed invariant subspaces `Q ∈ 𝒬_c` in which each isomorphism class occurs only
   finitely often. Let `σ` be irreducible and unitary. A bounded intertwiner from `σ` to this
   Hilbert sum is determined by its components in the spaces `Q`. By Schur's lemma, each
   component lies in a space of intertwiners `σ → Q` of dimension at most one, and is zero
   unless `Q ≅ σ`. So `Hom_{G(F_∞)}(σ, L²(H_c \ G(F_∞)))` has dimension at most the number of
   `Q ∈ 𝒬_c` isomorphic to `σ`, which is finite. Summing over the finitely many `c` shows that
   `Hom_{G(F_∞)}(σ, L²([G])^K)` is finite-dimensional.
6. **One intertwiner for each counted member.** Let `i` be counted; by the remark after the
   statement, `σ` is then unitary and strongly continuous. The irreducible unitary
   representation `P i` of `G(𝔸_F) = G(F_∞) × G(𝔸_{F,f})` factors as `τ_∞ ⊗̂ τ^∞` (Getz–Hahn,
   Theorem 6.6.1), and `(P i)^K = τ_∞ ⊗̂ (τ^∞)^K`, which is nonzero by condition 1 of the
   statement. The operators on `τ_∞ ⊗̂ τ^∞` commuting
   with `τ_∞ ⊗ I` are the operators `I ⊗ B` (Folland, Theorem 7.11). The orthogonal projection
   onto the image of the isometry `f` of condition 2 is one of them, so that image is `τ_∞ ⊗ ℓ` for a
   line `ℓ`, and `σ ≅ τ_∞`. Composing `σ ≅ τ_∞` with `u ↦ u ⊗ v` for a nonzero `v ∈ (τ^∞)^K`
   gives a nonzero element `φ_i` of `Hom_{G(F_∞)}(σ, L²([G])^K)` with values in `P i`.
7. **Counting.** If `∑ a_i φ_i = 0` is a finite relation, the orthogonal projection onto `P j`
   gives `a_j φ_j = 0`, so `a_j = 0`. The maps `φ_i` are therefore linearly independent, and the
   set of counted `i` has at most `dim Hom_{G(F_∞)}(σ, L²([G])^K)` elements.

## Comparison with the source

DKV Appendix 2 (printed pp. 108–109) work with the full adelic centre `Z(𝔸_F)` and a unitary
central character `ω`, for a finite set `S` of places containing the archimedean ones. Their (1)
writes `G(𝔸_F)` as a finite union of double cosets `Z(𝔸_F) G(F) c G_S K`, and their (3) gives
discreteness and finite covolume of the image of `Γ_S^c` in `Z_S \ G_S`. Their lemma
identifies the `K`-fixed part of the cuspidal space `L²_0(G, ω)` of fixed central character
with a finite sum of spaces of cusp forms on `G_S`, which are discrete sums with finite
multiplicities. Page 109 then counts the isomorphism classes of the components `π^S` with fixed
`(K, π_S, ω)`.

The statement takes `S` to be the set of archimedean places, quotients only by `A_G`, fixes no
central character, and assumes that `[G]` is compact. These changes alter the index set and the
spaces. For `G = G_m` over `ℚ` and `K` the kernel of reduction modulo `5` on `Ẑ^×`, `[G]` is
`Ẑ^×`, on which `-1 ∈ G(ℝ)` acts by multiplication by `-1`. There DKV have one double coset
(`Z = G`), while step 2 gives two slices, the classes of `(ℤ/5)^×` modulo `±1`. Likewise
`L²([G])^K` has dimension four, while its part with trivial central character has dimension one.
Hence steps 2–5 do not invoke DKV's decomposition or lemma. The slices come from the compactness
of `[G]`, the discreteness of `Γ_c` from that of `G(F)`, and the finite multiplicity from the
compact quotient decomposition of the Library. Finally, the statement counts the members of an
orthogonal family rather than isomorphism classes; the intertwiner count of step 7 gives the
finiteness of the members directly. The fixed archimedean type is the existence of the isometric
intertwiner in condition 2, which makes no reference to a factorization of `P i`.

## Use

For the unit group of a central division algebra with compact canonical quotient, a common
finite level of the members of a Hecke class and a fixed transported archimedean type give the
hypotheses of the proposition for an orthogonal family of Hecke-class summands. The proposition
then bounds the number of such summands.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). Appendix 2, printed pp. 108–109: the finite double coset decomposition (1) with
  the full centre, the discrete groups `Γ_S^c` of finite covolume (3), the lemma identifying the
  `K`-fixed cusp forms of central character `ω` with a finite sum of spaces of cusp forms on
  `G_S`, their decomposition as discrete sums with finite multiplicities, the dimension formula
  for the intertwiners, and the finiteness of the number of `π^S` with fixed `(K, π_S, ω)`. Used
  here for the pattern of the argument and for the comparison above.
* J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations, with a view toward
  trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024. Retained source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`. Theorem 6.6.1, printed
  p. 170: an irreducible unitary representation of `G(𝔸_F)` is `π_∞ ⊗̂ π^∞`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, second edition, CRC Press, 2015.
  Retained source `folland-2015-abstract-harmonic-analysis-second`, SHA-256
  `c82467bfa77428c32d3e1a5d1cbdc11129511e0c61da2f9d8fbc717776b9e542`. Theorem 7.11, printed
  p. 234: the commutant of `S ⊗ I` for an irreducible set `S`.
