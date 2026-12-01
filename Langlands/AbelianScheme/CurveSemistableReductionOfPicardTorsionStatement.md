# Semistable reduction of a curve with a rational point and full ℓ-torsion

`Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionStatement`
is the core case of the semistable reduction theorem for curves in the
Artin–Winters method: a smooth proper geometrically connected curve over the
fraction field of a discrete valuation ring, with a rational point and with
full `ℓ`-torsion in its Picard group for a prime `ℓ > 768 g` different from the
residue characteristic, is the generic fibre of a normal semistable curve over
the discrete valuation ring, without any extension of the base. The module
states the proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `R : Type u` (`IsDiscreteValuationRing R`, a
  domain) with fraction field `K` (`IsFractionRing R K`) and residue field
  `k = IsLocalRing.ResidueField R`;
- a scheme `C` with a morphism `c : C ⟶ Spec K` such that
  `IsSmoothProperCurve c` (from `Langlands/AbelianScheme/CurveAlbanese.lean`):
  `c` is smooth of relative dimension one, proper and geometrically connected;
- a natural number `ℓ`.

Write `g = c.genus`. The hypotheses are:

1. `ℓ` is prime;
2. `(ℓ : k) ≠ 0`: `ℓ` is different from the characteristic of the residue
   field `k`;
3. `768 * g < ℓ`;
4. `C` has a `K`-rational point: a morphism `s : Spec K ⟶ C` with
   `s ≫ c = 𝟙`;
5. there is an injective group homomorphism
   `φ : Multiplicative (Fin (2 * g) → ZMod ℓ) →* C.Pic`: the Picard group of
   `C` contains a subgroup isomorphic to `(ℤ/ℓℤ)^{2g}`.

The conclusion is that there are a scheme `X : Scheme.{u}`, a morphism
`x : X ⟶ Spec R` and a morphism `i : C ⟶ X` such that

- `IsSemistableCurve x` (from `Langlands/AbelianScheme/SemistableCurve.lean`):
  `x` is proper and flat, and its fibre over the geometric point given by an
  algebraic closure of the residue field of each point of `Spec R` is a
  reduced, connected, one-dimensional curve each of whose points is a smooth
  point or an ordinary double point;
- `Langlands.AlgebraicGeometry.HasNormalStalks X`: every stalk of `X` is an
  integrally closed domain;
- the square

  ```
  C  ---i--->  X
  |            |
  c            x
  v            v
  Spec K ---> Spec R
  ```

  is a pullback (`IsPullback i c x (Spec.algebraMap R K)`), so `C` is the
  generic fibre of `X`.

The genus is `AlgebraicGeometry.Scheme.Hom.genus` of the weil-conjectures
package, the `K`-dimension of the space `Γ(C, Ω¹_{C/K})` of global
differential forms. For a smooth proper curve it equals the arithmetic genus
`AlgebraicGeometry.Scheme.arithmeticGenus K C = dim_K H¹(C, 𝒪_C)`
(`AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus`), which is the genus of
the Stacks Project (Algebraic Curves, Definition 8.1). The Picard group is
`AlgebraicGeometry.Scheme.Pic` of the same package: the isomorphism classes of
invertible sheaves of modules, with the group law
`AlgebraicGeometry.Scheme.Pic.instCommGroup` induced by the tensor product.

## Relation to the sources

The Stacks Project, chapter *Semistable Reduction* (tag 0C2P), version
ed88ff78, registered as `stacks-project-ed88ff78-semistable-reduction`
(printed page numbers equal PDF page numbers), proves the semistable
reduction theorem (Theorem 18.1, tag 0CDN, printed p. 58) by first passing
to a finite separable extension and a localization of the integral closure
(the reduction step at the beginning of Sections 15, 16 and 17) and then
treating the following situation, stated in the paragraph after that
reduction step in each section. `R` is a discrete valuation ring with fraction field
`K` and residue field `k`, `C` is a smooth projective curve over `K` with
`H⁰(C, 𝒪_C) = K`, of genus `g`, with a `K`-rational point, and:

- genus zero (Section 15, tag 0CDK, printed pp. 54–55): no further
  hypothesis; then `C ≅ P¹_K` and `P¹_R` is a smooth model;
- genus one (Section 16, tag 0CEG, printed pp. 55–57): `Pic(C)[ℓ] ≅ (ℤ/ℓℤ)^{⊕2}`
  for a prime `ℓ ≥ 7` different from the characteristic of `k`;
- genus at least two (Section 17, tag 0CEI, printed pp. 57–58):
  `Pic(C)[ℓ] ≅ (ℤ/ℓℤ)^{⊕2g}` for a prime `ℓ ≥ 768 g` different from the
  characteristic of `k`.

In each case the sections prove that `C` has semistable reduction
(Definition 14.6, tag 0CDH, printed p. 54): by Lemma 14.5 (tag 0CDG, printed
pp. 53–54) every minimal model of `C` is at-worst-nodal of relative dimension
one over `R`. A minimal model (Definition 8.4, tag 0C2V, printed p. 34) is a regular proper
model of `C` without exceptional curves of the first kind. A model (Section 8)
is a flat morphism of finite type `X → Spec R` with an isomorphism of `C` onto
its generic fibre.

Minimal models exist over every discrete valuation ring (Proposition 8.6,
tag 0C2W, printed p. 35). The proof takes for `X` the scheme theoretic image of
`C` in some `P^n_R`, a projective model of `C`, and resolves its singularities
by Lipman's theorem: chapter *Resolution of Surfaces* (tag 0ADW), registered
as `stacks-project-ed88ff78-resolution-of-surfaces`, Theorem 14.5 (tag 0BGP,
printed p. 42). That theorem applies to a two-dimensional integral Noetherian
scheme satisfying its condition (4): the normalization `X^ν → X` is finite,
`X^ν` has finitely many singular points, and the completion of the local ring
of `X^ν` at each of these points is normal. Lemmas 8.2 and 8.3 (tags 0C2T and
0C2U, printed pp. 33–34) verify condition (4) for a model of a smooth curve
over an arbitrary discrete valuation ring `R`, with no excellence hypothesis
on `R`. Lemma 8.2 obtains the finiteness of the normalization and the
normality of the completed local rings by base change to the completion of
`R`. Lemma 8.3 obtains the finiteness of the singular locus from the fact that
a discrete valuation ring is J-2. Lemma 8.3 also shows that the resolution is
again a model of `C`. Contracting exceptional curves of the first kind
(Lemma 8.5, tag 0CD9, printed pp. 34–35) then gives a minimal model.

The Lean statement follows from these results:

- Hypotheses. A smooth proper curve over a field is projective, and
  `H⁰(C, 𝒪_C) = K` because `C` is proper, geometrically reduced and
  geometrically connected over `K`. A prime `ℓ > 768 g` satisfies `ℓ ≥ 7`
  when `g = 1` and `ℓ ≥ 768 g` when `g ≥ 2`. The Lean statement assumes an
  injective homomorphism `(ℤ/ℓℤ)^{2g} → Pic(C)` instead of an isomorphism
  `Pic(C)[ℓ] ≅ (ℤ/ℓℤ)^{⊕2g}`. Both are equivalent: the image of such a
  homomorphism is contained in `Pic(C)[ℓ]`, which injects into
  `Pic(C_{K̄})[ℓ] ≅ (ℤ/ℓℤ)^{⊕2g}` (Stacks Project, chapter *Algebraic Curves*,
  registered as `stacks-project-ed88ff78-algebraic-curves`, Lemma 17.1,
  tag 0C1Z, printed p. 36; `ℓ` is invertible in `K` because it is invertible
  in `k`). Moreover, the arguments of Sections 16 and 17 use only the lower
  bound `dim_{𝔽_ℓ} Pic(C)[ℓ] ≥ 2g`, through Lemmas 13.3 and 13.4 (tags 0CAD
  and 0CAE, printed pp. 49–50) and Proposition 7.4 (tag 0C9X, printed p. 32).
- Conclusion. Take for `X` a minimal model, `x` its structure morphism and
  `i` the isomorphism of `C` onto the generic fibre followed by the inclusion
  of the generic fibre; the square is then a pullback. `X` is regular, so its
  local rings are regular local rings, hence integrally closed domains. `X` is
  proper and flat over `R`. Its generic geometric fibre `C_{K̄}` is a smooth
  connected curve. Its special geometric fibre `X_{k̄}` is one-dimensional
  (Lemma 20.1 of *Algebraic Curves*, tag 0C59, printed p. 49), connected
  (because `H⁰(X, 𝒪_X) = R`, by Zariski's connectedness theorem), and its
  closed points are smooth points or nodes, whose completed local rings are
  isomorphic to `k̄[[u, v]]/(uv)` (*Algebraic Curves*, Definitions 16.2 and
  19.1, tags 0C1W and 0C47, printed pp. 34 and 40); in particular it is
  reduced. The non-closed points of the geometric fibres are generic points
  of their irreducible components, where the local ring is a finitely
  generated field extension of transcendence degree one of an algebraically
  closed field, hence formally smooth over it. These are the conditions of
  `IsSemistableCurve`.

The original source of the method is M. Artin and G. Winters, *Degenerate
fibres and stable reduction of curves*, Topology 10 (1971); the Stacks
Project chapter follows it.
