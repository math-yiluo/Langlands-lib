# Lifting analytic sections over affine opens near the fibres of a morphism

## Statement

`ComplexAffineSectionLiftingStatement` concerns the following data:

- complex schemes `X` and `Y` (objects of `Over (Spec ℂ)`), locally of finite type over `ℂ`,
  with `X` reduced and `Y` affine;
- a morphism `f : X ⟶ Y` over `ℂ`;
- an affine open `U` of `X`;
- an epimorphism `p : G ⟶ F` of coherent `𝒪_X`-modules.

Write `Xᵃⁿ = complexPoints X`, `fᵃⁿ = complexPointMap f`, `U(ℂ) = complexZariskiOpen X U` and
`pᵃⁿ = (complexModuleAnalytification X).map p`. Consider the presheaves of abelian groups on
`Yᵃⁿ` given by

`V ↦ Gᵃⁿ(U(ℂ) ∩ (fᵃⁿ)⁻¹(V))` and `V ↦ Fᵃⁿ(U(ℂ) ∩ (fᵃⁿ)⁻¹(V))`.

In Lean these are the underlying abelian presheaves of the analytifications, composed with
`interPreimage (complexPointMap f) (complexZariskiOpen X U)`. The statement asserts that the
morphism between them induced by `pᵃⁿ` is locally surjective
(`Presheaf.IsLocallySurjective` for the topology of `Yᵃⁿ`). Explicitly, take an open `V ⊆ Yᵃⁿ`,
a point `b ∈ V` and a section `s` of `Fᵃⁿ` over `U(ℂ) ∩ (fᵃⁿ)⁻¹(V)`. Then there is an open
`V' ⊆ V` containing `b` such that the restriction of `s` to `U(ℂ) ∩ (fᵃⁿ)⁻¹(V')` is the image
under `pᵃⁿ` of a section of `Gᵃⁿ`.

This file states the assertion and does not prove it.

## Mathematical origin

The statement is a consequence of Cartan's Theorem B. Sources:

- H. Cartan, *Faisceaux analytiques sur les variétés de Stein*, Séminaire Henri Cartan 1951–52,
  exposé 18 (source `cartan-1951-52-seminaire-expose-18-stein`):
  - §4, Théorème B (printed p. 18-7, PDF p. 8): `Hᵠ(X, 𝓕) = 0` for `q ≥ 1` on a Stein
    manifold;
  - §5, Corollaire 2 (printed p. 18-8, PDF p. 9): where Theorem B holds, sections of a quotient
    of a sheaf by a coherent analytic subsheaf lift;
  - §3, Proposition 4 (printed pp. 18-5 to 18-6): extension by zero from a closed submanifold
    preserves coherence.
- J.-P. Serre, *Géométrie algébrique et géométrie analytique* (source `serre-1956-gaga`):
  - n° 3, Proposition 1 (printed p. 5): ideal sheaves of closed analytic subsets are coherent,
    so extension by zero from a closed analytic subset preserves coherence;
  - n° 9, Proposition 10 (printed p. 17): analytification is exact and preserves coherence.

The argument runs as follows.

1. Since `U` and `Y` are affine and of finite type, `U(ℂ)` is a closed analytic subset of some
   `ℂᴹ` and `Yᵃⁿ` one of some `ℂᴺ`.
2. Take for `V'` the trace on `Yᵃⁿ` of a small open ball `Δ` around `b`. Through the graph of
   `fᵃⁿ`, the open `U(ℂ) ∩ (fᵃⁿ)⁻¹(V')` is a closed analytic subset of the Stein manifold
   `ℂᴹ × Δ`.
3. The kernel of `pᵃⁿ` is the analytification of the coherent kernel of `p` (GAGA, n° 9), so it
   is coherent. Extended by zero, it is coherent on `ℂᴹ × Δ` (GAGA, n° 3, Proposition 1).
4. By Theorem B its first cohomology over `U(ℂ) ∩ (fᵃⁿ)⁻¹(V')` vanishes. By Corollaire 2,
   every section of `Fᵃⁿ` over this open lifts to `Gᵃⁿ`.

The assertion is local on `Yᵃⁿ` and restricted to affine `U`. That is the form in which Theorem
B enters the Čech arguments in Grothendieck, SGA 1, Exposé XII, proof of Théorème 4.2,
case 1). There, the opens of the standard cover of `ℙʳ` over a ball are Stein. Reducedness of
`X` matches the Library's analytification, which is built from holomorphic functions on the
complex points.
