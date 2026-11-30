# An irreducible summand of `L²([G])` is isotypic at the archimedean place

Module `Langlands.Global.CompactQuotientArchimedeanIsotypicStatement`, namespace
`Langlands.Global.RestrictionSplitCentre`. It states one proposition,
`CompactQuotientArchimedeanIsotypicStatement`, and contains no proof.

In words: let `T₀` be an irreducible closed `G(𝔸_F)`-invariant subspace of `L²([G])`. Any two
irreducible closed `G(F_∞)`-invariant subspaces of `T₀` are unitarily equivalent as
representations of `G(F_∞)`. Both are equivalent to the archimedean component `π_∞` of `T₀`.

## Library notation

* `F : Type` is a number field and `G : GroupScheme (Spec (CommRingCat.of F))` an affine group
  scheme over `F`, locally of finite type, with `hG : IsConnectedReductive G`.
* `CanonicalQuotient F G` is the canonical quotient `[G] = A_G G(F) \ G(𝔸_F)`, and
  `canonicalMeasure F G` its canonical measure (module
  `Langlands.Global.AdelicRestrictionSplitCentreCanonical`). `L²([G])` is
  `Lp ℂ 2 (canonicalMeasure F G)`.
* `canonicalL2RightAction F G centralSplitTorusCharacter hG` is the right regular representation
  `R` of `G(𝔸_F) = AdelicGroupPoints F G` on `L²([G])`. Here `centralSplitTorusCharacter` is the
  proof of `CentralSplitTorusCharacterStatement` (module
  `Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof`).
* `InfiniteAdelicGroupPoints F G` is `G(F_∞)`, the points over `F_∞ = ∏_{v | ∞} F_v`.
  `AdelicGroupPoints.ofInfinite F G : G(F_∞) → G(𝔸_F)` is the inclusion with finite component `1`
  (module `Langlands.Global.AdelicGroupProduct`). `R.comp (ofInfinite F G).toMonoidHom` is the
  restriction of `R` to `G(F_∞)`.
* `Langlands.Analysis.IsIrreducibleSubrepresentation ρ V` (module
  `Langlands.Representation.Unitary.DiscretePart`) says that `V` is a nonzero closed `ρ`-invariant
  subspace whose only closed `ρ`-invariant subspaces are `0` and `V`.

## The statement

`CompactQuotientArchimedeanIsotypicStatement` is the following proposition. Let `F`, `G`, `hG` be
as above, and assume `CompactSpace (CanonicalQuotient F G)`. Let `T₀`, `W₁`, `W₂` be subspaces of
`L²([G])` such that:

* `IsIrreducibleSubrepresentation R T₀`;
* `W₁ ≤ T₀` and `W₂ ≤ T₀`;
* `IsIrreducibleSubrepresentation (R.comp (ofInfinite F G).toMonoidHom) Wⱼ` for `j = 1, 2`.

Then there is a linear isometric equivalence `u : W₁ ≃ₗᵢ[ℂ] W₂` such that, for `g ∈ G(F_∞)` and
`x, y ∈ W₁` with `y = R(ofInfinite g) x` in `L²([G])`, also `u y = R(ofInfinite g) (u x)`. The
intertwining condition is stated on elements of `W₁` whose images in `L²([G])` are related by the
action. Thus no restricted action on `Wⱼ` has to be formed.

## Why the statement is true

1. **Factorization.** `R` is a unitary representation of `G(𝔸_F)` on `L²([G])`, so `T₀` is an
   irreducible unitary representation of `G(𝔸_F) = G(F_∞) × G(𝔸_{F,f})`. By Getz–Hahn,
   Theorem 6.6.1, `T₀ ≅ π_∞ ⊗̂ π^∞` on a Hilbert space tensor product `H_∞ ⊗̂ H^∞`, with `π_∞` an
   irreducible unitary representation of `G(F_∞)` and `π^∞` one of `G(𝔸_{F,f})`. The proof there
   combines the type I property of the groups `G(F_v)` for `v | ∞` (Getz–Hahn, Theorem 3.10.2)
   with the tensor product decomposition of the irreducible representations of a product with a
   type I factor (Folland, Theorem 7.17 of the second edition). The action of `G(F_∞)` on `T₀` is
   `π_∞ ⊗ I`.
2. **Commutant.** By Folland, Theorem 7.11, the bounded operators on `H_∞ ⊗̂ H^∞` commuting with
   every `π_∞(g) ⊗ I` are the operators `I ⊗ B` with `B` bounded on `H^∞`. Indeed, only scalars
   commute with the irreducible `π_∞` (Schur's lemma).
3. **Irreducible subspaces.** Let `W ⊆ T₀` be a closed `G(F_∞)`-invariant subspace without closed
   invariant subspaces other than `0` and `W`. Its orthogonal projection commutes with `π_∞ ⊗ I`,
   so it is `I ⊗ Q` with `Q` an orthogonal projection on `H^∞`, and `W = H_∞ ⊗̂ Q(H^∞)`. For every
   nonzero `v ∈ Q(H^∞)`, `H_∞ ⊗ v` is a nonzero closed invariant subspace of `W`. So
   `W = H_∞ ⊗ v`, and `x ↦ x ⊗ v / ‖v‖` is a unitary equivalence from `π_∞` onto `W`.
4. **Conclusion.** `W₁` and `W₂` are both unitarily equivalent to `π_∞`. Composing one
   equivalence with the inverse of the other gives `u`.

The argument does not use the compactness of `[G]`. The hypothesis is part of the statement
because the statement is applied to compact quotients, such as the quotient of the units of a
central division algebra.

## Use

The statement lets one archimedean representation serve for all the members of a relative Hecke
class (`IsInDivisionHeckeClass`, module
`Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessStatement`). In a nonempty
class, choose an irreducible `G'(E_∞)`-invariant subspace `W₀ ≤ T₀` from the archimedean clause
for one member. For each member that clause supplies an irreducible `W ≤ T₀` and a linear isometry
from `W` into the member intertwining the archimedean actions. Composing it with the equivalence
`W₀ ≃ₗᵢ[ℂ] W` given by the statement yields an intertwining linear isometry from the same `W₀`
into every member. It is the analogue for `L²([G])` of
`Langlands.Automorphic.DivisionHeckeClass.CuspidalRealizationArchimedeanIsotypicStatement`, which
treats the closure of a cuspidal representation of `GL_n`.

## Sources

* J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations, with a view toward
  trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024. Retained source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`. Theorem 3.10.2, printed
  p. 97: the points of an affine algebraic group over a local field of characteristic zero form
  a type I group. Theorem 6.6.1, printed p. 170: an irreducible unitary representation of
  `G(𝔸_F)` is `π_∞ ⊗̂ π^∞`. Its proof cites Theorem 7.25 of the first edition (1995) of
  Folland's book, which is Theorem 7.17 of the second edition.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, second edition, CRC Press, 2015.
  Retained source `folland-2015-abstract-harmonic-analysis-second`, SHA-256
  `c82467bfa77428c32d3e1a5d1cbdc11129511e0c61da2f9d8fbc717776b9e542`. Theorem 7.11, printed
  p. 234: the commutant of `S ⊗ I` for an irreducible set `S`. Theorem 7.17, printed p. 237: if
  `G₁` or `G₂` is type I, every irreducible representation of `G₁ × G₂` is equivalent to an outer
  tensor product `π₁ ⊗ π₂`.
