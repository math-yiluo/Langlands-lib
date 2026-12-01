# Proportionality of the local terms of curve endomorphisms at one fixed point

Module `Langlands.Correspondence.Laumon.CurveEndomorphismGraphPointLocalTerm`, namespace
`Langlands.Henniart.Laumon`. It imports only
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTerm` (with the same `open`
lines and the same two removed instances, `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`) and states two propositions in the
universe `u` of `CurveAutomorphismGraphPointLocalTermStatement`. The module states these
propositions and does not prove them. [Lean source](CurveEndomorphismGraphPointLocalTerm.lean)

## Statements

**`CurveEndomorphismGraphPointLocalTermProportionalStatement`.** Let `ℓ` be a prime, `k` an
algebraically closed field of prime characteristic `p` (`[Fact (ringChar k).Prime]`) with
`p ≠ ℓ`, and `C` an object of `Over (Spec k)` that is smooth of relative dimension `1`, proper
and integral, as in `CurveAutomorphismGraphPointLocalTermStatement`. Let `x` be a point of the
underlying scheme of `C`. The statement asserts that there is an endomorphism `c` of the
monoidal unit `𝟙_` of `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧` (the category of `(point k).left`) with the following
property. For

- every endomorphism `h : C ⟶ C` in `Over (Spec k)` with `h ≠ 𝟙 C`,
- the graph correspondence `Correspondence.ofGraph 𝟙_ h v` of the monoidal unit `𝟙_` of
  `Dᵇc(C)⟦ℚ̄_ℓ⟧`, with `v` the inverse of the monoidal unit isomorphism `𝟙_ ≅ h^* 𝟙_` (Mathlib's
  `Functor.Monoidal.εIso`) of `boundedConstructibleUpperStar`,
- every presentation `F` of its fixed locus (weil-conjectures' `Correspondence.FixedLocus`),
- every `B` over `Spec k` that is quasi-compact and proper, every `j : B ⟶ F.F` whose underlying
  morphism is an open and a closed immersion, and every point `b` of `B` such that every point
  of `B` equals `b` and `F.ι` maps `j b` to `x`,

the local term of the trace class along `j` is

`(traceClass F).localTerm j = (length_{𝒪_{B,b}} 𝒪_{B,b}).toNat • c`,

with the `ℕ∞`-valued `Module.length` of the local ring `B.left.presheaf.stalk b` over itself,
read in `ℕ` by `ENat.toNat`. The constant `c` is chosen after `ℓ`, `k`, `C` and `x`, and before
`h`: it may depend on the curve and the point, and not on the endomorphism.

For `h = 𝟙 C` the hypotheses on `B` cannot hold: the fixed locus is then all of `C`, which is
connected and has more than one point, so it has no open and closed part with exactly one
point. The exclusion `h ≠ 𝟙 C` therefore removes only a vacuous case.

**`CurveAutomorphismGraphPointLocalTermProportionalReductionStatement`.** The implication
`CurveEndomorphismGraphPointLocalTermProportionalStatement → CurveAutomorphismGraphPointLocalTermStatement`,
both in the universe `u`.

## Source: SGA 5, Exposé III, (4.12.1), with coefficients `ℤ/ℓⁿ`

**Coefficients.** SGA 5, Exposé III, works over the spectrum `S` of a field, with a coefficient
ring `A` that is commutative, noetherian and annihilated by an integer invertible on `S`, and
with the categories `D_ctf(X)` of complexes of `A`-modules of finite tor-dimension with
constructible cohomology (III 1.1, printed p. 76). Formula (4.12.1) below is therefore a
statement about torsion coefficients. Over `S = Spec k` the rings `Λ_n = ℤ/ℓⁿ` satisfy this
hypothesis, as `ℓ ≠ p`; the coefficients `ℚ̄_ℓ` of the Lean statement do not, and are reached
below from the rings `Λ_n` through the limit `ℤ_ℓ = lim_n Λ_n` and extension of scalars.

**The formula.** SGA 5, Exposé III, 4.12, printed pp. 111–112, computes the local term of a
cohomological correspondence at an isolated fixed point. In the situation of III 4.7 let `z` be
an isolated point of the fixed scheme of correspondences `C' → X₁ × X₂` and `C'' → X₂ × X₁`,
lying over `a'` in `C'` and `a''` in `C''`. Assume that `c'₂` is quasi-finite and flat at `a'`
and `c''₁` is quasi-finite and flat at `a''`, that the complexes `L_i` are perfect near the
images of `z`, and that `u` and `v` are given near `a'` and `a''` by trace maps of `c'₂` and
`c''₁` composed with maps `s : c'₁^* L₁ → c'₂^* L₂` and `t : c''₂^* L₂ → c''₁^* L₁`. Then

`(4.12.1)  ⟨u, v⟩_z = (C'·C'')_z ⟨s_z̄, t_z̄⟩,`

where `(C'·C'')_z` is the local intersection term of the two correspondences, equal to the image
in `A` of the intersection multiplicity of `C'` and `C''` at `z` when they are closed subschemes
of `X₁ × X₂` with `X₁`, `X₂` smooth, and `⟨s_z̄, t_z̄⟩` is the pairing of the fibres of `s` and
`t` at a geometric point `z̄` over `z`.

**The local terms with coefficients `Λ_n`.** Fix `n ≥ 1` and take `A = Λ_n`, `X₁ = X₂ = C`,
`L₁ = L₂ = Λ_n` (the constant sheaf, which is perfect), `C'` the graph correspondence of `h` and
`C''` the diagonal. In weil-conjectures' convention the coefficient map of
`Correspondence.ofGraph` goes from `c₂^* K` to `c₁^! K` with `c₁ = 𝟙` and `c₂ = h`; in SGA 5's
notation the leg on which the trace map is taken is therefore the identity of `C`, which is
quasi-finite and flat, and the same holds for the diagonal. The maps `s` and `t` are the
canonical identification `h^* Λ_n ≅ Λ_n` and the identity, whose fibres at every geometric point
are the identity of `Λ_n`, so `⟨s_z̄, t_z̄⟩ = 1`. For `h ≠ 𝟙` the graph of `h` and the diagonal
are distinct integral curves on the smooth surface `C ×_k C`, and the length `m` of the local
ring of the one-point part `B` of the fixed scheme is their intersection multiplicity at the
point `z = (x, x)` (`CurveAutomorphismGraphPointLocalTerm.md`, section on the length of the
local ring as an intersection multiplicity; the computation there uses only that the graph of
`σ` and the diagonal are distinct integral curves on `C ×_k C`, and applies equally to an
endomorphism `h ≠ 𝟙`, whose graph is again an integral curve isomorphic to `C`). So (4.12.1)
gives, for the local term `LT_n` at `z` of this correspondence with coefficients `Λ_n`, an
element of `H⁰` of the dualizing complex of `B`, which is `Λ_n` as `B` has a single point over
the algebraically closed field `k`,

`LT_n = m · 1  in Λ_n.`

**Passage to `ℤ_ℓ` and `ℚ̄_ℓ`.** The elements `m · 1 ∈ Λ_n` are compatible under the reductions
`Λ_{n+1} → Λ_n` and form the element `m` of `ℤ_ℓ = lim_n Λ_n`, whose image in `ℚ̄_ℓ` under
`ℤ_ℓ ⊂ ℚ_ℓ ⊂ ℚ̄_ℓ` is `m · 1`. This is the usual passage from torsion to `ℓ`-adic coefficients:
in SGA 4½, Rapport 2.9–2.11, printed pp. 84–85, morphisms of `ℚ_ℓ`-sheaves `F ⊗ ℚ_ℓ` are
`Hom(F, G) ⊗_{ℤ_ℓ} ℚ_ℓ`, the cohomology with compact support of a constructible `ℚ_ℓ`-sheaf
`F' ⊗ ℚ_ℓ` is `(lim_n H^q_c(X, F' ⊗ ℤ/ℓⁿ)) ⊗_{ℤ_ℓ} ℚ_ℓ`, and the important computations are
made with `ℤ/ℓⁿ`-sheaves, passing to `ℚ_ℓ`-sheaves only at the end.

**The comparison this requires.** Formula (4.12.1) is about the local terms `LT_n`; the local
term in the Lean statement is formed with `ℚ̄_ℓ` coefficients, in the endomorphisms of the unit
of `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧` (weil-conjectures' `Correspondence.traceClass` and
`BorelMooreSection.localTerm`). The derivation therefore needs the following compatibility,
which is not part of (4.12.1): the local term along `j` of the graph correspondence of the
constant complex `ℚ̄_ℓ` with its coefficient map `h^* ℚ̄_ℓ ≅ ℚ̄_ℓ` is the image under
`ℤ_ℓ → ℚ̄_ℓ` of the element `(LT_n)_n` of `lim_n Λ_n`. In the `ℓ`-adic formalism of Bhatt and
Scholze (pro-étale topology) the ingredients of such a construction, the six operations and
Verdier duality, are compatible with reduction modulo `ℓⁿ` and with extension of scalars:

- constructible `ℤ_ℓ`-complexes `K` are `ℓ`-adically complete, `K ≃ R lim_n (K ⊗^L ℤ/ℓⁿ)`, and
  their reductions `K ⊗^L ℤ/ℓⁿ` are constructible `ℤ/ℓⁿ`-complexes, which are the same as those
  of the étale topology; over a geometric point the constructible `ℤ_ℓ`-complexes are the
  perfect `ℤ_ℓ`-complexes, so the endomorphisms of the unit there form `ℤ_ℓ = lim_n Λ_n`
  (Definition 6.5.1, Example 6.5.2, Lemma 6.5.4 and the proof of Lemma 6.5.3, p. 49);
- `f_*`, `f_!` and `f^!` commute with reduction modulo `ℓⁿ` (Lemma 6.5.11 (3), p. 51, as used in
  the proof of Lemma 6.7.2, p. 55; Definition 6.7.6, p. 56; Lemmas 6.7.16–6.7.19, pp. 57–58),
  and the dualizing complex is the limit of the dualizing complexes `ω_n` with coefficients
  `ℤ/ℓⁿ`, with `ω ⊗ ℤ/ℓⁿ ≃ ω_n` (Lemma 6.7.20 and its proof, p. 58); on a geometric point it is
  the coefficient ring itself (Remark 6.7.21, p. 58);
- `ℚ̄_ℓ`-coefficients are obtained from the rings of integers of the finite extensions `E` of
  `ℚ_ℓ` by a colimit and by inverting `ℓ`, with the six operations defined on the resulting
  constructible categories (Lemma 6.8.2, pp. 58–59; Proposition 6.8.14 and Remark 6.8.15,
  pp. 61–62);

page numbers being those of arXiv:1309.1198v2. These results compare the operations, not the
trace classes and their local terms; the comparison of local terms stated above is the
additional step on which the derivation rests. This file neither states nor proves that
comparison, nor any comparison between weil-conjectures' `ℚ̄_ℓ` categories and the étale
categories with coefficients `ℤ/ℓⁿ`.

**What the statement keeps.** The proportionality statement retains only that the local term is
the length `m` times a factor independent of `h`; it does not assert the value of the factor.
This makes it insensitive to normalizations at the point `x`. The trace class
(weil-conjectures' `Correspondence.traceClass`) is defined through Verdier duality without any
choice, but a computation of it through cycle classes of the graph and the diagonal uses purity
isomorphisms `Rf^! ℚ̄_ℓ ≅ ℚ̄_ℓ(d)[2d]` for smooth `f`, and weil-conjectures'
`smoothOrientationOfSmooth` is the canonical orientation only where one is known to exist and a
non-canonical isomorphism otherwise. Likewise, if the comparison of local terms holds only up to
a unit depending on `C` and `x`, for instance because the identifications used in it are
normalized differently from those of SGA 5, that unit is the same for all `h`. Such factors are
absorbed by `c`.

Compare Raynaud 1965 (Séminaire Bourbaki, exposé 286), §4, printed p. 136, where the
contribution of a fixed point of an automorphism of a curve to the Lefschetz formula is read as
the multiplicity of the fixed point (`CurveAutomorphismGraphPointLocalTerm.md`, section on the
source).

## The reduction statement

`CurveAutomorphismGraphPointLocalTermProportionalReductionStatement` asserts that the
proportionality statement implies `CurveAutomorphismGraphPointLocalTermStatement`. The
mathematical content is that the factor `c` is `1`, which a constant endomorphism shows:

- In the target statement, `B` has exactly one point `b`, and its image `y` under `j ≫ F.ι` is
  a closed point of `C`: the composite `B → C` is proper over `k` (as `B` is proper and `C` is
  separated over `k`), so its image `{y}` is closed. As `k` is algebraically closed, `y` is a
  `k`-rational point; let `x₀ : Spec k → C` be the corresponding section.
- Apply the proportionality statement at the point `y`. For `h = σ.hom` it gives
  `LT_j = length 𝒪_{B,b} • c`, so it suffices to show `c = 1`.
- The constant endomorphism `const x₀ : C → Spec k → C` is not the identity, since `C` has more
  than one point (a closed point of an integral curve is not its generic point). Its fixed locus
  is `Spec k`, mapped to `C` by `x₀`: the equalizer of `𝟙` and `const x₀` is the locus where a
  point equals `x₀`. Take `B = Spec k` and `j = 𝟙`; the local ring of `Spec k` at its point is
  the field `k`, of length `1`. So the proportionality statement gives `LT = c` for the constant
  endomorphism.
- The local term of the graph of a constant endomorphism at its fixed point is `1`. The stalk
  map of `const x₀` at `x₀` factors through the residue field `k`, so it sends the maximal ideal
  `𝔪` of `𝒪_{C,x₀}` to `0 ⊆ 𝔪²`, and the graph of `const x₀` is contracting at `x₀` in the sense
  of weil-conjectures (`Correspondence.isContractingAt_ofGraph_of_map_maximalIdeal_le_sq`). Its
  local term is then the trace of the coefficient map on the stalk at `x₀`
  (`Correspondence.localTerm_traceClass_ofGraph_eq_trace_of_isContractingAt`), the trace of the
  identity of `ℚ̄_ℓ`, which is `1`. Hence `c = 1`.

## Declarations used

`CurveAutomorphismGraphPointLocalTermStatement` of
`Langlands.Correspondence.Laumon.CurveAutomorphismGraphPointLocalTerm`; weil-conjectures'
`Correspondence.ofGraph`, `Correspondence.FixedLocus`, `Correspondence.traceClass` and
`BorelMooreSection.localTerm`, and `boundedConstructibleUpperStar` with Mathlib's
`Functor.Monoidal.εIso`, as in that statement; weil-conjectures' `ProEtale.CondensedRing.point`
(`point k`, `Spec k` as an object of `Over (Spec k)`); Mathlib's `Module.length` and
`ENat.toNat`. The explanation also cites weil-conjectures' `smoothOrientationOfSmooth`,
`Correspondence.isContractingAt_ofGraph_of_map_maximalIdeal_le_sq` and
`Correspondence.localTerm_traceClass_ofGraph_eq_trace_of_isContractingAt`.

## Literature

- SGA 5: A. Grothendieck et al., *Cohomologie ℓ-adique et fonctions L*, edited by L. Illusie,
  Lecture Notes in Mathematics 589, Springer (1977); Exposé III, 1.1 (printed p. 76) and 4.12
  (printed pp. 111–112).
- SGA 4½: P. Deligne et al., *Cohomologie étale*, Lecture Notes in Mathematics 569, Springer
  (1977); Rapport, 2.9–2.11 (printed pp. 84–85).
- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  99–201, cited from arXiv:1309.1198v2; §§6.5, 6.7 and 6.8.
- M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes (d'après Ogg-Šafarevič et Grothendieck)*, Séminaire Bourbaki 1964/65, exposé 286;
  Séminaire Bourbaki 9 (1966), 129–147; §4, printed p. 136.
