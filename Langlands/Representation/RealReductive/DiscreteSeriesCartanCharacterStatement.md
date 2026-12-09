# Characters of discrete series and their limits on a compact Cartan subgroup

`Langlands.RealReductive.DiscreteSeriesCartanCharacterStatement` is S14.5 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).
It is stated for a linear real reductive group `R : RealReductiveGroup 𝔸 G` with
`R.IsConnectedRealPoints`, the scope of the real points of a connected algebraic group, which
permits several connected components of `G` and of `⁰G = R.zeroGroup`. Such an `R` is of inner
type by the theorem `connectedRealPointsInnerType`, and the statement uses that proof `hR` to form
`R₀ = R.zeroReductive hR`, the real reductive structure on `⁰G`.

Throughout, `𝔥` is a θ-stable Cartan subalgebra of split rank `0` (`R.IsEllipticCartan 𝔥`),
`B = R.cartanSubgroup 𝔥 ≤ ⁰G` its Cartan subgroup, `P` a positive system
(`R.IsCartanPositiveSystem 𝔥 P`), `B̃ = R.rhoCover 𝔥 P` the ρ-cover
`{(h, z) ∈ B × ℂˣ : z² = ξ_{2ρ}(h)}`, `Δ = R.weylDenominator 𝔥 P` the Weyl denominator
`Δ(h, z) = z ∏_{α ∈ P} (1 − ξ_α(h)⁻¹)`, `W(⁰G, B) = R.cartanWeylGroup 𝔥` and
`q = (dim 𝔭 − dim 𝔞_G)/2 = ½ dim(⁰G/K)`.

## The auxiliary definitions

* `R.IsDiscreteSeriesModuloSplit μ χ δ`: `δ` is a *discrete series of `G` modulo `A_G`* in the
  sense fixed in the design note under S6.5: `δ` is irreducible, satisfies `IsDiscreteSeries` for
  the Haar measure `μ` of `⁰G`, `χ : A_G → ℂˣ` is continuous, and every `a ∈ A_G` acts on `δ` by
  the scalar `χ(a)⁻¹`.
* `R.IsNondegenerateLimitModuloSplit hR χ δ`: `χ` is continuous, `A_G` acts on `δ` by `χ⁻¹`, and
  the restriction `δ.restrict R.zeroGroup` is a nondegenerate limit of discrete series of `⁰G`
  (`IsNondegenerateLimit` for `R₀`). This is the design note's "representation of `G` with an
  `A_G`-character whose restriction to `⁰G` is a nondegenerate limit of discrete series".
* `R.IsGenuineRhoCoverCharacter 𝔥 P η`: `η : B̃ → ℂˣ` is a continuous homomorphism with
  `η(h, −z) = −η(h, z)`; equivalently `η(1, −1) = −1`.
* `R.rhoCoverWeylTranslate 𝔥 n P P' F`, for `n` in the normalizer of `B` in `⁰G`, `P'` the
  positive system `n · P = {α ∘ Ad(n)⁻¹ : α ∈ P}` (`IsConjugatePositiveSystem`) and a function
  `F` on `B̃`, is `(h, z) ↦ F(n⁻¹ h n, z ∏_{α ∈ P' \ P} ξ_α(h))`. The map
  `(h, z) ↦ (h, z ∏_{α ∈ P' \ P} ξ_α(h))` (`rhoCoverTransfer`) carries the ρ-cover of `P` to that
  of `P'`, and `(h, z) ↦ (n⁻¹ h n, z)` carries the ρ-cover of `P'` back to that of `P`, as in the
  conjugation clause of `InvariantIntegralRegularityStatement`. The point is evaluated through
  `rhoCoverExtend`, so no membership proof enters the definition. For the character
  `ξ_λ(h, z) = z ξ_{λ−ρ}(h)` the translate is `ξ_{n·λ}`, with `n·λ = λ ∘ Ad(n)⁻¹`: this is the
  action `η ↦ w · η` of `W(⁰G, B)` on characters of `B̃`, the covers being identified as in the
  design note's D14.2.
* `R.IsWeylAlternatingExpansion 𝔥 P Θ η c`: on the regular points of `B̃`
  (`rhoCoverRegularSet`, `ξ_α(h) ≠ 1` for `α ∈ P`),
  `Δ(h, z) Θ(h) = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)(h, z)`. The functions `w ↦ ε_I(w)` and
  `w ↦ w · η` on `W(⁰G, B)` are given as functions on the quotient, constrained at the class of
  every element `n` of the normalizer: `ε_I` there is `R.imaginarySignature 𝔥 P (n · P)` and
  `w · η` is `rhoCoverWeylTranslate n`. The definition thus also asserts that both values depend
  only on the class of `n`. The positive system `n · P` is a finite set of roots for every such
  `n`, so every class is constrained. The sum is a `finsum`; `W(⁰G, B)` is finite
  (`finite_cartanWeylGroup_of_innerType`).
* `R.IsRhoCoverCoefficient 𝔥 P Θ η c`: `c` is the coefficient of `η` in `Δ Θ`, that is,
  `Δ Θ = c η + Σ_{η' ∈ s} a(η') η'` on the regular points of `B̃` for some finite set `s` of
  continuous characters not containing `η` and some coefficients `a`. When `η` is continuous, at
  most one `c` qualifies: distinct continuous characters of `B̃` are linearly independent, and a
  linear relation on the dense set of regular points extends to `B̃` by continuity.
* `R.IsRhoCoverDifferential 𝔥 P η λ`, for `λ : 𝔥 → ℂ`: `η(h exp Y, z e^{ρ(Y)}) = η(h, z) e^{λ(Y)}`
  for every `(h, z) ∈ B̃` and `Y ∈ 𝔥 ∩ ⁰𝔤`, the left side being `rhoCoverCurve`. Only the
  restriction of `λ` to `𝔥 ∩ ⁰𝔤` is determined. For split rank `0`, `𝔥 = (𝔥 ∩ 𝔨) ⊕ 𝔞_G` and
  `𝔥 ∩ ⁰𝔤 = 𝔥 ∩ 𝔨`; the coroot vectors `H_α` of `rootPairing` lie in `𝔥 ∩ 𝔨`, because the roots
  vanish on the central `𝔞_G` and the trace form is definite on `𝔞_G` and makes `𝔨` and `𝔭`
  orthogonal. So `R.IsRegularParameter 𝔥 λ` (`⟨λ, α⟩ ≠ 0` for every root `α`) depends only on the
  differential, and "the differential of `η` is regular" is
  `∃ λ, IsRhoCoverDifferential η λ ∧ IsRegularParameter λ`.
* `R.HasSignedCartanNumerator 𝔥 P₀ P Θ λ`, for positive systems `P₀` and `P` and `λ : 𝔥 → ℂ`:
  some genuine character `η` of `B̃` with differential `λ` (`IsRhoCoverDifferential`) satisfies
  `IsWeylAlternatingExpansion 𝔥 P Θ η c` with `c = (−1)^q ε_I(P₀, P)`, where
  `ε_I(P₀, P) = R.imaginarySignature 𝔥 P₀ P`. This is the common conclusion of (a′) and (a″).

## The statement

Call `δ` *admissible* for `χ` if `IsDiscreteSeriesModuloSplit μ χ δ` or
`IsNondegenerateLimitModuloSplit hR χ δ` holds. For `𝔥`, `P` as above and every Haar measure `μ`
on `⁰G`:

* (a) for every admissible `δ` and every regular character function `Θ` of `δ` for `χ` and `μ`
  (`IsRegularCharacterFunction`), there are a genuine character `η` of `B̃` and `c ∈ ℂ` with
  `Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` on the regular points of `B̃`. In the design note's
  notation, `Δ Θ_δ = Σ_w c_w η_w` with `η_w = w · η_1` and `c_w = ε_I(w) c_1`.
* (a′) let `⁰G` be connected. Let `A_G` act on `δ` by `χ⁻¹` for a continuous `χ` and let `Θ` be
  a regular character function of `δ`. Let the restriction `δ.restrict R.zeroGroup` be the
  discrete series of `⁰G` of regular parameter `λ₀` on a compact Cartan subalgebra `𝔱` of the
  Lie algebra of `⁰G`, in the sense of the design note's D7.1‴ (`IsDiscreteSeriesOfParameter`
  for `R₀`, with some Haar measure `μ₀` of `⁰G`). Suppose that `𝔱 ⊆ 𝔥` inside `𝔸` and that the
  positive system of `λ₀` (`R₀.positiveRootsOfForm 𝔱 λ₀`) is the restriction to `𝔱` of a
  positive system `P₀` of `𝔥`. Then `HasSignedCartanNumerator 𝔥 P₀ P Θ λ` holds for some `λ`
  that agrees with `λ₀` on `𝔱`: the expansion of (a) holds with `c = (−1)^q ε_I(P₀, P)`
  (so `c = (−1)^q` for `P = P₀`) and a genuine `η` of differential `λ`.
* (a″) let `⁰G` be connected, let `δ` be admissible for `χ` (the standing hypothesis of the
  design note, as in (a)) and let `Θ` be a regular character function of `δ` for `χ` and `μ`.
  Let the restriction of `δ` to `⁰G` (as a representation of the identity component of `R₀`,
  which is `⁰G`) be the limit of discrete series `π(λ₀, Δ⁺)` of data `(𝔱, λ₀, Δ⁺)` in the
  sense of D7.2 (`IsLimitOfDiscreteSeries` for `R₀.identityComponent`). Suppose that `𝔱 ⊆ 𝔥`
  inside `𝔸` and that `Δ⁺` is the restriction to `𝔱` of a positive system `P₀` of `𝔥`. Then
  the conclusion of (a′) holds. The predicate of D7.2 alone also admits the translates that
  are zero: for compact `SU(2)` at `λ₀ = 0`, take `μ = ρ` (so `π_ρ` is trivial) and `F` the
  defining representation, of lowest weight `−ρ`; then `F ⊗ π_ρ = F` has infinitesimal
  character `2ρ`, and its projection to infinitesimal character `0` is the zero module, as
  Knapp's test in Theorem 12.26 (b), printed p. 460, predicts (the only simple root is compact
  and orthogonal to `λ₀`). The zero representation has the regular character function `0`.
  Both admissibility alternatives require an irreducible representation, so they exclude it.
* (b) let `η` be a genuine character of `B̃`.
  * If some `n` in the normalizer of `B` with `ε_I(P, n · P) = −1` fixes `η`
    (`rhoCoverWeylTranslate n η = η`), then for every admissible `δ` and every regular character
    function `Θ` of `δ`, the coefficient of `η` in `Δ Θ` is `0`.
  * Otherwise there are an admissible `δ`, a character `χ` and a regular character function `Θ`
    of `δ` for `χ` and `μ` in which `η` has a nonzero coefficient. Moreover `δ` is a discrete
    series modulo `A_G` if the differential of `η` is regular, and a nondegenerate limit modulo
    `A_G` if it is singular.

The connection between the Lie algebras in (a′) and (a″) is made inside `𝔸`. The parameter of
(a′) and the data of a limit of discrete series of `R₀.identityComponent` in (a″) live on a Lie
subalgebra `𝔱` of the Lie algebra of `⁰G`, and `𝔥` is a Lie subalgebra of the Lie algebra of
`G`; all are subspaces of `𝔸`, and the statement compares forms at elements with the same image
in `𝔸`. The design note gives the discrete series formula for the predicate of D7.1‴ and the
limit formula for that of D7.2. At a regular parameter the two predicates differ:
`IsDiscreteSeriesOfParameter` contains `IsDiscreteSeries`, which includes unitarity in the given
Hilbert norm, while `IsLimitOfDiscreteSeries` is a condition on the Harish-Chandra module, and
Knapp 1986, printed p. 460, identifies the translate at a regular parameter with a discrete
series only up to infinitesimal equivalence. The statement therefore has a clause for each.

## Mathematical content and the sources

For `𝔥` of split rank `0` every root of `𝔥` is imaginary: the roots vanish on the central
`𝔞_G`, and `𝔥 ∩ ⁰𝔤` lies in `𝔨`. Hence `ε_I(P, n · P) = (−1)^{#(n · P \ P)}` is the sign `det(w)`
of the Weyl group element `w` of `n`, acting on `𝔥` (for a group of inner type `W(⁰G, B)` acts
through the complex Weyl group). With this, (a′) for `P = P₀` is the formula of
Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples* (1986),
Theorem 12.7 (a), printed p. 436: the numerator `Δ Θ_λ` of the discrete series character on the
compact Cartan subgroup is `(−1)^q Σ_{w ∈ W_K} (det w) ξ_{wλ}`, `Δ⁺` making `λ` dominant
(Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
Theorem 16, printed p. 96). In the Library's terms this is the formula of
`IsDiscreteSeriesCharacterFormula` multiplied by `ξ_ρ`: `Δ = ξ_ρ ∏_{α ∈ Δ⁺} (1 − ξ_{−α})` and
`ξ_ρ ξ_{wλ−ρ} = ξ_{wλ}`, and for connected `⁰G` the groups `W(⁰G, B)` and `W(B : G⁰)` agree.
For another positive system `P` the Weyl denominator changes by
`∏_{α ∈ P \ P₀} (1 − ξ_{−α}) = (−1)^{#(P \ P₀)} ξ_{ρ_{P₀} − ρ_P} ∏_{α ∈ P \ P₀} (1 − ξ_α)`,
which gives the factor `ε_I(P₀, P)`; for regular `λ₀` this is the sign
`ε(λ) = sign ∏_{α ∈ P} ⟨α, λ⟩` of Harish-Chandra's Theorem 16. For `G = SL(2, ℝ)`, `D_n^+`
(`n ≥ 2`), `P₀ = {α}` and `P = {−α}`, the cover `B̃_P` consists of the pairs `(k_θ, z)` with
`z² = e^{−2iθ}`, and the numerator is `Δ_P(k_θ, z) Θ_{D_n^+}(k_θ) = z e^{inθ}` (Knapp 1986,
Proposition 10.14, printed p. 345). It equals `e^{i(n−1)θ}` at the lift `z = e^{−iθ}` and
`−e^{i(n−1)θ}` at `z = −e^{−iθ}`; the character `(k_θ, z) ↦ z e^{inθ}` is genuine with
differential `(n − 1) α / 2 = λ`, and the factor is `(−1)^q ε_I(P₀, P) = (−1)(−1) = 1`.

For (a″), Knapp defines the limit `π(λ₀, Δ⁺)` as `ψ_λ^{λ+μ}(π_{λ+μ})` with the tensoring
functor of his §X.9 (§XII.7, printed p. 460), and Theorem 12.26, printed p. 460, lists its
properties for connected groups. The proof of Theorem 12.26 (a), printed p. 462, obtains the
character of `π(λ₀, Δ⁺)` from the character formula of `π_{λ+μ}` by moving the parameter from
`λ + μ` to `λ` with fixed coefficients, and the proof of Theorem 12.26 (b′), printed p. 466,
displays the result on `B`: `τ_B = (−1)^q Σ_{w ∈ W_K} (det w) ξ_{wλ₀}`, with `Δ⁺` in place of
the positive system of `λ₀`. This is (a″).

For disconnected `⁰G`, part (a) comes from the description of `δ` by representations of a
subgroup of finite index. Knapp 1986, §XII.8, printed pp. 467–472, carries this out for the
discrete series of the groups `M` of parabolic subgroups `MAN` of a linear connected semisimple
group: with `M^# = M_0 Z_M`, Proposition 12.32, printed pp. 470–471, shows that every discrete
series representation of `M` is induced from a discrete series representation `π^{M^#}(λ, χ)`
of `M^#`, and (12.78) writes its restriction to `M^#` as the sum of the `π^{M^#}(wλ, χ)` over
`w ∈ W(B^− : M)/W(B^− : M_0)`. When `δ` restricts in this way to a sum over an orbit of the
normalizer, its character on `B` is the corresponding sum of the characters of (a′) and (a″),
which is the form of (a). The coefficients satisfy `c_w = ε_I(w) c_1` because `Θ` is invariant under
conjugation by the normalizer, while `Δ` changes by `ε_I(w)` under `w`. The design note's
example `R = GL_2(ℝ)` shows that the character may vanish on `B`: there `⁰G = SL^±(2, ℝ)` and
`B = SO(2)`, and the element `diag(1, −1)` inverts `B` and has `ε_I = −1`. At `dη = 0` the
nondegenerate limit induced from `D_1^+` restricts to `SL(2, ℝ)` as `D_1^+ ⊕ D_1^−`, whose
character on `B` is `0`: by Knapp 1986, Corollary 10.13 with `n = 1`, printed p. 343, its
numerator on the elements conjugate to `k_θ` is `−e^{i(n−1)θ} + e^{−i(n−1)θ} = 0`.

Part (b) follows from (a): the coefficient of `η` is `c_1` times the sum of `ε_I(w)` over the
`w` with `w · η_1 = η`, which vanishes when an element of signature `−1` fixes `η`. Otherwise the
discrete series of regular parameter `dη`, or the nondegenerate limit of parameter `dη`, carried
to `G` as in S6.5 and S6.1′ of the design note, has `η` with a nonzero coefficient. In the
singular case the hypothesis gives a compact regularity condition: the reflection `s_α` in a
compact root `α` with `⟨dη, α⟩ = 0` lies in `W(⁰G, B)`, fixes `η` and has `ε_I = −1`, so when no
element of signature `−1` fixes `η`, no compact root is orthogonal to `dη`. This is sufficient
for the nondegeneracy test of Knapp 1986, Theorem 12.26 (b), printed p. 460, which the Library's
`IsNondegenerateParameter` (inside `IsNondegenerateLimit`) takes over: no simple compact root of
`Δ⁺` is orthogonal to the parameter, and then `π(dη, Δ⁺)` is nonzero. The test is weaker than the
absence of orthogonal compact roots: for `SU(2, 1)` at `λ = 0` and `Δ⁺` with simple roots
`e₁ − e₃` and `e₃ − e₂`, the compact root `e₁ − e₂` is orthogonal to `λ`, but no simple root is
compact and the limit is nonzero (Knapp 1986, printed p. 467). Knapp–Zuckerman 1982, Part II,
§12, printed p. 473, use a different notion of nondegenerate data: no root orthogonal to the
parameter has its reflection realized in the group, noncompact roots included. That finer
notion is the Library's `IsFineLimit`, which the statement does not use. Reflections in
noncompact roots realized in `⁰G` can fix `η`, as in the example `R = GL_2(ℝ)` above.

This file states the theorem and does not prove it.

## References

- Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit determination of the
  characters*, Acta Math. 116 (1966), 1–111: §41, Theorem 16, printed p. 96.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: Corollary 10.13, printed p. 343; Theorem 12.7, printed
  p. 436; §XII.7, Theorem 12.26 and its proof, printed pp. 460–467; §XII.8, Proposition 12.32
  and (12.78), printed pp. 467–472.
- A. W. Knapp and G. J. Zuckerman, *Classification of irreducible tempered representations of
  semisimple groups*, Part II, Ann. of Math. 116 (1982): §12, printed p. 473.
