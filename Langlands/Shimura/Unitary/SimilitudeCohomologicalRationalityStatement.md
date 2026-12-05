# Rationality of cohomological finite parts of the Harris similitude group

This file states `SimilitudeCohomologicalRationalityStatement` and does not prove it.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a central simple unitary datum of degree `n` over the
CM extension `F / E` (`E` totally real): `A` is a central simple `F`-algebra of dimension `n²`
with an involution of the second kind. `C` are Harris signature charts of
`D.toSecondKindInvolution` for a CM type `Φ`. Let `GG` be the similitude group of
`D.rationalInvolution` over `ℚ`, so that `GG(ℚ) = {x ∈ A^× : x x* ∈ ℚ^×}`. Its archimedean
pair `(𝔤, K_∞) = D.archimedeanPair C` (module
`Langlands.Shimura.Unitary.SimilitudeHarishChandraPair`) has `𝔤 = D.complexLieAlgebra` and
`K_∞ = D.archimedeanCentralizer C`, the centralizer in `GG(ℝ)` of the Hodge homomorphism.
The automorphic forms `𝒜(GG) = D.automorphicForms C` (module
`Langlands.Shimura.Unitary.SimilitudeAutomorphicForms`) carry right translation by `K_∞`
(`D.automorphicKAction C`), by `GG(𝔸_f)` (`D.automorphicFiniteAction C`), and the derivative
of right translation by `𝔤_ℂ` (`D.automorphicLie C`).

## Statement

Assume that `A` is a division algebra (`D.IsDivision`). Let

* `K₀` be a number field with an embedding `j₀ : K₀ → ℂ`, and `ρ₀` an algebraic
  representation of `D.rationalInvolution.baseChange K₀` on a finite-dimensional
  `K₀`-vector space `W` that is absolutely irreducible: its action on `K̄₀ ⊗_{K₀} W`, `K̄₀` an
  algebraic closure of `K₀`, is irreducible;
* `(ρ_∞, π_∞)` a `(𝔤, K_∞)`-module for `D.archimedeanPair C` on a complex vector space
  `V_∞ : Type` that is irreducible (`IsGKModule`, `IsIrreducibleGKModule`);
* `π_f` a representation of `GG(𝔸_f) = D.rationalInvolution.FiniteAdelicPoints` on a complex
  vector space `V_f : Type` that is irreducible (`Representation.IsIrreducible`) and
  admissible (`Langlands.IsAdmissible`: smooth, with finite-dimensional fixed vectors under
  every open subgroup);
* `Ξ : V_∞ ⊗_ℂ V_f → 𝒜(GG)` an injective complex linear map with
  `Ξ ∘ (ρ_∞(k) ⊗ 1) = R(k) ∘ Ξ` for `k ∈ K_∞`, `Ξ ∘ (π_∞(x) ⊗ 1) = R(x) ∘ Ξ` for `x ∈ 𝔤_ℂ`, and
  `Ξ ∘ (1 ⊗ π_f(h)) = R(h) ∘ Ξ` for `h ∈ GG(𝔸_f)`.

These are the conditions of `IsCohomologicalAutomorphicFinitePart` (module
`Langlands.Shimura.Unitary.SimilitudeCohomologicalForms`), with `π_f` complex rather than the
base change of a representation over a number field, and with irreducibility and admissibility
of `π_f`. Suppose that for some degree `i` the relative cohomology

`H^i(𝔤, K_∞; π_∞ ⊗ ξ) = (D.archimedeanPair C).tensorCohomology ρ_∞ π_∞ (D.coefficientKRepresentation C ρ₀) (D.coefficientLie ρ₀) i`

is nonzero (`Nontrivial`), where `ξ = ℂ ⊗_{K₀,j₀} W` carries the action
`D.coefficientKRepresentation C ρ₀` of `K_∞` and the Lie action `D.coefficientLie ρ₀`. Then
there are

* a number field `K`, a ring homomorphism `ι : K₀ → K` and an embedding `j : K → ℂ` with
  `j ∘ ι = j₀`;
* a representation `π_K` of `GG(𝔸_f)` on a `K`-vector space `V : Type`;
* a complex linear isomorphism `e : ℂ ⊗_{K,j} V ≃ V_f` with
  `e ∘ (1 ⊗ π_K(h)) = π_f(h) ∘ e` for every `h ∈ GG(𝔸_f)`.

So `π_f` has a model `π_K` over a number field `K` that contains the field of definition `K₀`
of the coefficient system, compatibly with the embeddings into `ℂ`. Extending scalars of `ρ₀`
along `ι` then gives a coefficient system over the same field `K` with the same complex
coefficient module `ℂ ⊗_{K,j} (K ⊗_{K₀} W) ≅ ℂ ⊗_{K₀,j₀} W`.

## Source

Clozel (L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de `GL(n)`*, Publ. Math. IHÉS 73 (1991), §5, printed p. 134) considers the group `G`
of Kottwitz attached to a division algebra with an involution of the second kind (the
similitude group `GG` here) and a representation `T` of `G(𝔸)` occurring in
`L²(G(ℚ) A_G \ G(𝔸))`. Assuming (5.5), `H^i(𝔤, K_∞; T_∞ ⊗ ξ_ℂ) ≠ 0` for some `i` and an
irreducible rational representation `ξ_ℂ` of `G(ℂ)`, he states that `T_f = ⊗_p T_p` is defined
over a number field, citing Clozel (*Motifs et formes automorphes: applications du principe de
fonctorialité*, in *Automorphic Forms, Shimura Varieties, and L-functions*, Vol. I, Academic
Press, 1990, Proposition 3.16, printed pp. 122–123), and then chooses a number field `L ⊂ ℂ` over
which both `T_f` and `ξ_ℂ` are defined. The statement here is this rationality, with the
common field of definition expressed by `ι` and `j ∘ ι = j₀`.

Proposition 3.16 of the 1990 paper (attributed there to Drinfeld and Manin) concerns an
irreducible subquotient `W` of the Betti cohomology `H^•(S̃, 𝒱)` of a tower of locally
symmetric spaces with coefficients `𝒱` defined over a number field `E`, under the action of
`G(𝔸_f)`. Its proof runs as follows. The Betti cohomology has an `E`-structure
`H^•_B(S̃, 𝒱_E)` preserved by the Hecke correspondences. For a compact open `K` with
`W^K ≠ 0`, the Hecke algebra `ℋ = C_c^∞(G(𝔸_f) // K)` is defined over `ℚ`, acts irreducibly
on `W^K`, and this action determines `W`. By Burnside's theorem the irreducible subquotients
of `T_E ⊗_E ℂ` and of `T_E ⊗_E Q̄`, where `T_E = H^•_B(S̃, 𝒱_E)^K`, coincide, so `W^K` is the
extension of scalars of an irreducible subquotient over `Q̄`, which is defined over a finite
extension `E'` of `E`; so `W` is rational over `E'`. Clozel remarks there that a submodule `W`
need not be of the form `W_{E'} ⊗_{E'} ℂ` for a subspace `W_{E'}` of the `E'`-cohomology;
correspondingly the statement here gives an abstract model `π_K` of `π_f`, not a subspace of
the cohomology.

To apply the proposition to `π_f`, one uses Matsushima's formula for the compact quotients of
the division group: for a small compact open `U ⊆ GG(𝔸_f)` with `π_f^U ≠ 0`, the embedding `Ξ`
gives `π_f^U ⊗ H^i(𝔤, K_∞; π_∞ ⊗ ξ)` as a Hecke-stable direct summand of the cohomology
`H^i(S_U, 𝒱_ℂ)` of the Shimura variety of level `U` with the local system attached to `ρ₀`;
the Betti cohomology `H^i(S_U, 𝒱_{K₀})` is a `K₀`-structure of it, stable under the Hecke
algebra.

## Remarks on the hypotheses

* The division hypothesis makes the arithmetic quotients compact, which is the setting of
  Clozel's §5 and of Matsushima's formula in the form used above.
* The coefficient system is assumed absolutely irreducible, as `ξ_ℂ` is irreducible in (5.5).
  No regularity of the highest weight and no rank condition on `D` are assumed.
* The representation `π_f` is assumed irreducible and admissible, as for the finite part of an
  irreducible representation occurring in `L²` (`T_f` in Clozel). The occurrence in `L²` is
  replaced by the embedding `Ξ` of `π_∞ ⊗ π_f` into the automorphic forms, the form used by
  `IsCohomologicalAutomorphicFinitePart`.
* The conclusion is the existence of the model, in the form needed to produce a finite part over
  a number field `K` for `IsCohomologicalAutomorphicFinitePart`: composing `Ξ` with
  `1 ⊗ e` gives an embedding of `π_∞ ⊗ (ℂ ⊗_{K,j} V)` intertwining `1 ⊗ (π_K(h) ⊗ ℂ)` with
  right translation by `h`.
