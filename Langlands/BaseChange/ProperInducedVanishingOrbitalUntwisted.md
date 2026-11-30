# Orbital integrals of test functions killing the properly induced characters

The module `Langlands.BaseChange.ProperInducedVanishingOrbitalUntwisted` specializes
`ProperInducedVanishingOrbitalStatement` (module
`Langlands.BaseChange.ProperInducedVanishingOrbitalStatement`) to the trivial extension
`E = F`, `σ = 1`, `l = 1`. In that case it is a statement about ordinary characters and orbital
integrals on `GL_n(F)`. The module proves this specialization from
`ProperInducedVanishingOrbitalStatement` and does not prove that statement itself.

## Statement

`ProperInducedVanishingOrbitalUntwistedStatement.{u, uW}` is the implication

```
ProperInducedVanishingOrbitalStatement.{u, u, uW} → (untwisted vanishing)
```

The untwisted vanishing says the following. Let `F : Type u` be a nonarchimedean local field
of characteristic zero and `0 < n`. Give `GL_n(F) = GeneralLinear n F` its Borel σ-algebra and
the topological instances `LocalFieldTopology.generalLinear_t2Space`,
`generalLinear_locallyCompactSpace` and `generalLinear_totallyDisconnectedSpace`. Let `μ` be a
Haar measure on `GL_n(F)` and `f : SchwartzBruhat (GL_n(F))`. Assume that for every
`B : GeneralLinear.BlockShape n` with `2 ≤ B.length` and every irreducible admissible
`Ξ : Representation ℂ (B.Levi F) X` on `X : Type uW` whose unnormalized smooth induction
`Ind_B(Ξ) = Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))` is
irreducible, `Character.distribution μ (Ind_B(Ξ)) h f = 0` for every admissibility proof `h`.
Then `OrbitalIntegralsVanishOffElliptic μ ⇑f`: the orbital integrals of `f` vanish at every
regular semisimple element that is not regular elliptic, for every right Haar measure on its
centralizer and every compatible quotient measure.

Henniart–Lemaire 2011, II.5.14, Proposition 2 (2), proves the vanishing of the σ-orbital
integrals off the σ-elliptic set for a fixed-central-character pseudo-coefficient of a strongly
irreducible σ-discrete series representation. Its proof deduces that vanishing from the
vanishing of the properly induced twisted traces (part (1)), by descent to a proper Levi
subgroup. The Library states the corresponding descent implication for any compactly supported
test function with vanishing properly induced twisted traces as
`ProperInducedVanishingOrbitalStatement`. Its Markdown explains how this statement relates to
the proposition. The statement here is that premise specialized to `E = F`, `σ = 1`, `l = 1`.
For `σ = 1`, every representation is σ-stable, and by Schur's lemma the twisting isomorphisms
of an irreducible admissible representation are the nonzero scalars. So the twisted traces in
the hypothesis are scalar multiples of ordinary traces.

The theorem `orbitalIntegralsVanishOffElliptic_of_properInducedVanishing` states the same
implication for arbitrary instances `[MeasurableSpace (GL_n(F))] [BorelSpace (GL_n(F))]
[T2Space (GL_n(F))] [LocallyCompactSpace (GL_n(F))] [TotallyDisconnectedSpace (GL_n(F))]`.
This makes it easy to use inside other proofs. `properInducedVanishingOrbitalUntwisted` proves
the statement from it.

## Proof

1. **σ-regular and σ-elliptic for `σ = 1`.** For `σ = 1` and `l = 1`, the norm `cyclicNorm 1 1 δ`
   is `δ`, and `baseChange F F n` is the identity. So `δ` is norm-associated with `γ`
   exactly when `γ` and `δ` are conjugate. Regular semisimplicity and regular ellipticity are
   conjugation invariant (`isRegularSemisimple_conj_iff`, `isRegularElliptic_conj_iff`). Hence
   `IsSigmaRegular 1 1 δ ↔ IsRegularSemisimple δ` (`isSigmaRegular_one_one_iff`) and
   `IsSigmaElliptic 1 1 δ ↔ IsRegularElliptic δ` (`isSigmaElliptic_one_one_iff`).
2. **σ-orbital integrals for `σ = 1`.** The entrywise action of `σ = 1` is the identity
   homomorphism (`entrywiseAut_one_toMonoidHom`). The σ-centralizer and σ-orbital integral are
   the twisted centralizer and twisted orbital integral for this homomorphism. For the identity
   homomorphism they are, by definition, the centralizer `glCentralizer` and the orbital
   integral `orbitalIntegral`. `orbitalIntegral_eq_zero_of_twist_eq_id` transfers the vanishing
   of the twisted orbital integrals, over all right Haar measures and compatible quotient
   measures, along an equation `θ = MonoidHom.id G`. With step 1 this gives
   `orbitalIntegralsVanishOffElliptic_of_sigma_one`:
   `SigmaOrbitalIntegralsVanishOffElliptic 1 1 μ f → OrbitalIntegralsVanishOffElliptic μ f`.
3. **The hypothesis of `ProperInducedVanishingOrbitalStatement`.** Write `n = r + 1`. Replace the
   given σ-algebra by the Borel one (`BorelSpace`). Then apply the statement at `F`, `E = F`,
   `σ = 1`, `l = 1` (`isCyclicAlgebra_one`), `r`, `μ`, `f`. Let `Ξ` be as there, with `Ind_B(Ξ)`
   irreducible and admissible, and let `A'` be an isomorphism of `Ind_B(Ξ)` onto its conjugate
   by `σ = 1`. Another such isomorphism is the identity, `sigmaIntertwinerOne`. Schur's lemma
   in the form `exists_twistedDistribution_eq_smul_of_equiv` (module
   `Langlands.BaseChange.TwistedCharacter.EquivariantLine`) gives `a : ℂ` with
   `twistedDistribution μ Ind_B(Ξ) h A' = a • twistedDistribution μ Ind_B(Ξ) h id`.
   By `twistedDistribution_one`, the twisted distribution for the identity is
   `Character.distribution`, which vanishes at `f` by hypothesis. So the twisted trace at `A'`
   vanishes, and the statement gives `SigmaOrbitalIntegralsVanishOffElliptic 1 1 μ ⇑f`. Step 2
   concludes.

## Sources

- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.5.14, Proposition 2 (2) and its proof,
  printed pp. 115–117. The proposition concerns fixed-central-character pseudo-coefficients.
  Its proof is the source of the descent argument that `ProperInducedVanishingOrbitalStatement`
  states for arbitrary compactly supported test functions.
- D. Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986): the space
  `A(G)` (printed p. 2) and Theorem A (b) (printed p. 3). For a reductive group with compact
  centre, Theorem A (b) characterizes the compactly supported locally constant functions whose
  orbital integrals vanish on the regular non-elliptic classes as those `f` with
  `Tr Π(f*) = 0`, `f*(g) = f(g⁻¹)`, for every `Π` in the span of the properly induced
  classes. This is a compact-centre analogue of the statement here. It is not used in the
  proof.
