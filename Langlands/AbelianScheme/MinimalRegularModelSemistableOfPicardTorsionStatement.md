# Minimal regular models of pointed curves with full ℓ-torsion are semistable

`Langlands.AbelianScheme.MinimalRegularModelSemistableOfPicardTorsionStatement`
is the positive genus case of the Artin–Winters argument as given in the
Stacks Project (*Semistable Reduction*, Sections 16 and 17): if a smooth
proper geometrically connected curve of genus `g > 0` over the fraction field
of a discrete valuation ring has a rational point and full `ℓ`-torsion in its
Picard group for a prime `ℓ > 768 g` different from the residue
characteristic, then every minimal regular model of the curve is a
semistable curve. The module states the proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `R : Type u` (`IsDomain R`,
  `IsDiscreteValuationRing R`) with fraction field `K : Type u`
  (`IsFractionRing R K`) and residue field `k = IsLocalRing.ResidueField R`;
- a scheme `C : Scheme.{u}` with a morphism `c : C ⟶ Spec K` such that
  `IsSmoothProperCurve c` (from `Langlands/AbelianScheme/CurveAlbanese.lean`:
  `c` is smooth of relative dimension one, proper and geometrically
  connected);
- a natural number `ℓ`.

Write `g = c.genus`. The hypotheses are:

1. `0 < g`;
2. `ℓ` is prime;
3. `(ℓ : k) ≠ 0`: `ℓ` is different from the characteristic of `k`;
4. `768 * g < ℓ`;
5. `C` has a `K`-rational point: a morphism `s : Spec K ⟶ C` with
   `s ≫ c = 𝟙`;
6. there is an injective group homomorphism
   `φ : Multiplicative (Fin (2 * g) → ZMod ℓ) →* C.Pic`: the Picard group of
   `C` contains a subgroup isomorphic to `(ℤ/ℓℤ)^{2g}`.

The conclusion is that for every scheme `X : Scheme.{u}` and morphisms
`x : X ⟶ Spec R`, `i : C ⟶ X` with `IsMinimalRegularModel c x i` (from
`Langlands/AbelianScheme/MinimalRegularModel.lean`: `X` is a regular proper
flat model of `C` from which every morphism of regular proper models is an
isomorphism), `IsSemistableCurve x` holds (from
`Langlands/AbelianScheme/SemistableCurve.lean`): `x` is proper and flat, and
its fibre over the geometric point given by an algebraic closure of the
residue field of each point of `Spec R` is a reduced, connected,
one-dimensional curve each of whose points is a smooth point or an ordinary
double point.

The genus is `AlgebraicGeometry.Scheme.Hom.genus` and the Picard group
`AlgebraicGeometry.Scheme.Pic`, both of the weil-conjectures package. For a
smooth proper curve the genus equals the arithmetic genus
`dim_K H¹(C, 𝒪_C)` (`AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus`),
the genus of the Stacks Project.

## Relation to the sources

Source: the Stacks Project, version ed88ff78 (printed page numbers equal PDF
page numbers), chapter *Semistable Reduction* (tag 0C2P), registered as
`stacks-project-ed88ff78-semistable-reduction`. After the reduction step at
the beginning of each section, the following situation is treated. `R` is a
discrete valuation ring with fraction field `K` and residue field `k`, `C` is
a smooth projective curve over `K` with `H⁰(C, 𝒪_C) = K`, of genus `g`, with a
`K`-rational point, and

- genus one (Section 16, tag 0CEG, printed pp. 55–57):
  `Pic(C)[ℓ] ≅ (ℤ/ℓℤ)^{⊕2}` for a prime `ℓ ≥ 7` different from the
  characteristic of `k`;
- genus at least two (Section 17, tag 0CEI, printed pp. 57–58):
  `Pic(C)[ℓ] ≅ (ℤ/ℓℤ)^{⊕2g}` for a prime `ℓ ≥ 768 g` different from the
  characteristic of `k`.

Each section takes a minimal model `X` of `C` (Definition 8.4, tag 0C2V,
printed p. 34; one exists by Proposition 8.6, tag 0C2W, printed p. 35) and
proves from its numerical type that its special fibre `X_k` is
at-worst-nodal. In genus one, case (A) ends with `X_k` a smooth curve and
case (B) with `X_k` at-worst-nodal; in genus at least two `X_k` is
at-worst-nodal. Nothing in the argument depends on the choice of the minimal
model, so it applies to every minimal model, and `X → Spec R` is then
at-worst-nodal of relative dimension one. This is condition (3) of Lemma 14.5
(tag 0CDG, printed pp. 53–54), which says that `C` has semistable reduction
(Definition 14.6, tag 0CDH, printed p. 54). Since minimal models are unique
in positive genus (Lemma 10.1, tag 0C6B, printed p. 39), conditions (2) and
(3) of Lemma 14.5 agree here anyway.

The Lean statement follows from these sections:

- Hypotheses. `IsSmoothProperCurve c` gives a smooth projective curve with
  `H⁰(C, 𝒪_C) = K`: a smooth proper curve over a field is projective, and
  `H⁰(C, 𝒪_C) = K` because `C` is proper, geometrically reduced and
  geometrically connected. A prime `ℓ > 768 g` satisfies `ℓ ≥ 7` when
  `g = 1` and `ℓ ≥ 768 g` when `g ≥ 2`. The injective homomorphism
  `(ℤ/ℓℤ)^{2g} → Pic(C)` is equivalent to the isomorphism
  `Pic(C)[ℓ] ≅ (ℤ/ℓℤ)^{⊕2g}` of the sections: its image lies in `Pic(C)[ℓ]`,
  which injects into `Pic(C_{K̄})[ℓ] ≅ (ℤ/ℓℤ)^{⊕2g}` (chapter *Algebraic
  Curves*, tag 0BRV, registered as `stacks-project-ed88ff78-algebraic-curves`,
  Lemma 17.1, tag 0C1Z, printed p. 36; `ℓ` is invertible in `K` because it is
  invertible in `k`). Moreover the arguments of Sections 16 and 17 use only
  the lower bound `dim_{𝔽_ℓ} Pic(C)[ℓ] ≥ 2g`, through Lemmas 13.3 and 13.4
  (tags 0CAD and 0CAE, printed pp. 49–50) and Proposition 7.4 (tag 0C9X,
  printed p. 32).
- Minimality. A model `X` with `IsMinimalRegularModel c x i` contains no
  exceptional curve of the first kind, so it is a minimal model in the sense
  of Definition 8.4. The Markdown of
  `Langlands/AbelianScheme/MinimalRegularModel.lean` shows this: an
  exceptional curve of the first kind lies in the special fibre and can be
  contracted (Lemma 8.5, tag 0CD9, printed pp. 34–35, through *Resolution of
  Surfaces*, Lemmas 16.8 and 16.11, tags 0C2M and 0C5P), and the contraction
  is a morphism of regular proper models that is not an isomorphism.
- Conclusion. A regular proper model that is at-worst-nodal of relative
  dimension one over `R` satisfies `IsSemistableCurve`. It is proper and
  flat. Its generic geometric fibre `C_{K̄}` is a smooth connected curve.
  Its special geometric fibre `X_{k̄}` is one-dimensional (*Algebraic
  Curves*, Lemma 20.1, tag 0C59, printed p. 49), connected (because
  `H⁰(X, 𝒪_X) = R`, by Zariski's connectedness theorem), and its closed
  points are smooth points or nodes, whose completed local rings are
  isomorphic to `k̄[[u, v]]/(uv)` (*Algebraic Curves*, Definitions 16.2 and
  19.1, tags 0C1W and 0C47, printed pp. 34 and 40); in particular it is
  reduced. The non-closed points of the geometric fibres are generic points
  of their irreducible components, where the local ring is a finitely
  generated field extension of transcendence degree one of an algebraically
  closed field, hence formally smooth over it.

The original source of the method is M. Artin and G. Winters, *Degenerate
fibres and stable reduction of curves*, Topology 10 (1971); the Stacks
Project chapter follows it.
