# Tempered `κ`-twisted traces detect regular `κ`-orbital integrals

`Langlands.BaseChange.KappaTwistedTemperedOrbitalDensityStatement.{u, v, uW}` states the
density lemma for determinant-weighted orbital integrals on `GL_n`, Waldspurger, Lemme III.1.
The file states the proposition and does not prove it.

## Statement

The universes are `u` for the base field `F`, `v` for the extension `E` and `uW` for the
spaces of the representations.

- `F` is a nonarchimedean local field of characteristic zero. `E` is a nonarchimedean local
  field that is a finite-dimensional `F`-algebra with its module topology.
- `σ : E ≃ₐ[F] E` satisfies `IsCyclicAlgebra σ d`, so `E/F` is cyclic of degree `d` with
  generator `σ`. The integer `n` is positive.
- `κ : F^× → S¹` is a continuous character whose kernel is the norm subgroup
  `LocalClassField.normSubgroup F E`.
- `GL_n(F)` carries its topology as a local field group and the Borel σ-algebra. `μ` is a
  Haar measure on it and `φ` a Schwartz–Bruhat function on it.

Assume that `twistedDistribution μ π hπ A φ = tr(π(φ) ∘ A)` vanishes for every irreducible
admissible tempered representation `π` of `GL_n(F)` on a complex vector space in `Type uW`,
every admissibility proof `hπ` and every `A` with `IsKappaIntertwiner κ π A`. Such an `A` is a
nonzero operator with `π(g) ∘ A = κ(det g) · (A ∘ π(g))` for all `g`, that is, a nonzero
intertwiner from `(κ ∘ det) ⊗ π` to `π`.

Then for every regular semisimple `γ` in `GL_n(F)` (separable characteristic polynomial,
`IsRegularSemisimple`), every Haar measure `μγ` on the centralizer `glCentralizer γ` that is
also right invariant, and every measure `νγ` on the quotient by the centralizer compatible with
`μ` and `μγ` (`IsCompatible`),

`kappaOrbitalIntegral κ γ νγ φ = 0`.

Here `kappaOrbitalIntegral` is the Henniart–Herb `κ`-orbital integral
`∫_{G_γ\G} φ(g⁻¹ γ g) κ(det g) dνγ(g)` when `κ ∘ det` is trivial on the centralizer
`G_γ`, and `0` otherwise. So the conclusion has content only at the elements whose centralizer
lies in the kernel of `κ ∘ det`.

## Relation to the source

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), Lemme III.1, printed p. 858, writes `ε` for the
character called `κ` here. For every irreducible admissible `π ≅ (ε ∘ det) π` it fixes an
operator `A^ε_π` with `A^ε_π ∘ π(g) = ε(det g)⁻¹ π(g) ∘ A^ε_π` for all `g` (III 1 (1)). This is
the relation `π(g) ∘ A = κ(det g) · (A ∘ π(g))` of `IsKappaIntertwiner`, and such an operator
is unique up to a nonzero scalar. Since `π(f)` has finite rank,
`tr(A^ε_π ∘ π(f)) = tr(π(f) ∘ A^ε_π)`. So the hypothesis here is the hypothesis of the lemma.
The lemma concludes that the `ε`-orbital integral
`I^ε_G(f, γ) = ∫_{T\G} ε(det g) f(g⁻¹ γ g) dg` of II 2 (printed p. 857), with `T` the
centralizer of `γ`, vanishes at every element `γ` of `H = GL_m(E)` that is regular semisimple
in `G = GL_{md}(F)`. This integral is `kappaOrbitalIntegral`. There `E/F` is unramified.

The statement here is more general in two respects.

- `γ` runs over all regular semisimple elements of `GL_n(F)`. At such an element with
  `κ ∘ det` trivial on its centralizer, `κ(det γ) = 1`, so `det γ` is a norm from `E`. This is
  the property of the elements of `H` that Waldspurger's proof uses: it lifts `γ` to the group
  `G*` of his II 5. At the other regular elements both sides of the statement are `0` by the
  definition of `kappaOrbitalIntegral`.
- `E/F` is any cyclic extension and `F` any nonarchimedean local field of characteristic zero.
  The proof in the source does not use that `E/F` is unramified.

Waldspurger's proof reduces the lemma to Kazhdan's density theorem, *Cuspidal geometry of
p-adic groups*, J. Analyse Math. 47 (1986), Theorem 0, printed p. 2, for the reductive group
`G* = {(g, x) ∈ GL_n(F) × E^× : det(g) N_{E/F}(x) = 1}` of his II 5 (printed p. 858). The image
of `G*` in `GL_n(F)` is the kernel `G'` of `κ ∘ det`. The proof describes the representations
`π` above as inductions from `G'` of tempered representations of `G*` trivial on
`ker N_{E/F}`. It also says that the argument of Bernstein–Deligne–Kazhdan–Vignéras,
*Représentations des groupes réductifs sur un corps local* (1984), adapts directly.

## Sources

- Waldspurger 1991, `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`,
  SHA-256 `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`, II 2, II 5 and
  Lemme III.1, printed pp. 857–859.
- Kazhdan 1986, `kazhdan-1986-cuspidal-geometry`, SHA-256
  `06821a391bee5ae07e42cd1c5dfacb0a040f1e6bf0a636c88401309a35b3a886`, Theorem 0, printed p. 2.
