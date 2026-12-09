# The Galois representation of a cohomological transfer

`HarrisCohomologicalTransferGaloisReductionStatement` is an implication with eight
premises and conclusion `HarrisCohomologicalTransferGaloisEveryDatumStatement.{uV}`.
The ambient namespace is `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`.
For each division datum of degree \(n=r+1\), the conclusion applies to a transfer
whose finite part has nonzero level-fixed vectors and occurs in automorphic
cohomology in degree \(r\). It asks for a continuous representation of
\(\operatorname{Gal}(\overline F/F)\) over \(\overline{\mathbf Q}_\ell\) of rank
\(a(r+1)\), with \(a>0\), satisfying `IsClozelAssociatedAt` for the given
\(\iota_\ell:\mathbf C\simeq\overline{\mathbf Q}_\ell\). The division, signature and
transfer conditions are those of the per-datum conclusion.

The four every-datum definitions quantify over the totally real field \(E\), the
CM quadratic extension \(F/E\), the algebra \(A\) and its unitary datum \(D\), and
the charts \(C\) for the CM section defined by \(L\) and \(\tau_0\). The underlying
field, algebra and coefficient spaces are in universe `0`. The trace and purity
definitions quantify over the geometric inputs, including the representability
witness and the family of rigidity witnesses, and retain the derived-category
universes `wS` and `wR`. The isolation definition uses the coefficient over a
number field and the small level. The real-test definition allows any coefficient
field \(L'\) in universe `0` with the specified scalar maps
\(\mathbf Q\to L'\to\mathbf C\).

## Premises

The status column records the declarations at Library commit
`d0d63b56d7205ec0747479b5c8e052e429e07827`.

| Premise | Discharger | Library status | Role and source |
| --- | --- | --- | --- |
| `DivisionCMRepresentabilityEveryDatumStatement` | `DivisionCMRepresentabilityStatement` on each datum. | Published statement. The theorem `divisionCMRepresentabilityStatement_of_premiseStatements` gives the conditional reduction to quasi-projective representability, Artinian lifting and discrete valuative existence. | Supplies the smooth projective moduli schemes at all small levels. Kottwitz [JAMS], §5, pp. 389–392. |
| `CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatumStatement` | `CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceStatement` on each datum. | Published statement. The geometric input is `CMHarrisKottwitzRegularSupportLefschetzGeometricSideStatement`, also published as a statement. The automorphic side is proved by `cmHarrisKottwitzAutomorphicCohomologyTrace`. | Compares the alternating Hecke–Frobenius trace with the alternating trace on automorphic cohomology. Kottwitz [Inv], (5.1)–(5.3), pp. 661–663, with Lemmas 3.1, 3.2 and 4.1, pp. 658–660. |
| `CMHarrisLambdaLevelFrobeniusPurityEveryDatumStatement` | `CMHarrisLambdaLevelFrobeniusPurityStatement` on each datum. | Published statement. The component statements are `CMHarrisCoefficientPointwisePurityStatement`, `CMHarrisCoefficientLambdaReductionStatement`, `CMHarrisLevelFrobeniusSpecializationStatement` and `SmoothProperLisseSystemPurityStatement`. | At good places, geometric Frobenius in degree \(i\) has weight \(i+\omega\), with \(\omega\) the scalar weight of the coefficient. Kottwitz [Inv], pp. 657 and 661, and Deligne [Weil II], Corollaire 3.3.6, p. 206. |
| `CMHarrisRegularSupportAutomorphicIsolationEveryDatumStatement` | `CMHarrisRegularSupportAutomorphicIsolationStatement` on each datum. | Published statement. | Supplies a smaller level, the positive powers of one Hecke element with regular support at an auxiliary place, and the automorphic trace \((-1)^r e\) times the spherical trace with \(e>0\). Kottwitz [Inv], pp. 655–656 and 663. The regular-support refinement uses the local idea in Labesse [Lab], §2, pp. 520–522. |
| `HarrisKottwitzRegularRealTestsEveryDatumStatement` | `KottwitzReal.HarrisKottwitzRegularRealTestsStatement` on each datum. | Published statement. `HarrisKottwitzRegularRealInputsReductionStatement` states the implication from `HarrisPseudoCoefficientExistenceStatement`, `HarrisRegularPseudoCoefficientStableOrbitalStatement` and `HarrisEulerPoincareTraceStatement`. | Supplies the averaged real test with regular stable orbital values and the Euler–Poincaré trace divided by \(N\), the product of the packet size and the component count. Kottwitz [Inv], Lemmas 3.1–3.2, pp. 658–660. |
| `KottwitzLocal.RegularStableOrbitalMatchingOnAllStatement.{0, 0, 0, 0}` | `RegularSimilitudeSphericalFundamentalLemma` through `RegularSimilitudeSphericalFundamentalLemmaImpliesKottwitz`. | Published statements for the matching, the fundamental lemma and the implication. | Supplies stable orbital matching for Kottwitz's test functions on all unramified charts at regular semisimple elements. Clozel [BC], Theorem 1.1, p. 256. Kottwitz [Inv], p. 663, uses matching to pass from (5.1) to (5.2). |
| `Langlands.LinearAlgebra.BoundedGradedIsolatedTraceStatement.{0, 0}` | `Langlands.LinearAlgebra.boundedGradedIsolatedTrace`. | Proved in `Langlands.LinearAlgebra.IsolatedTraceProof`. | Recovers the alternating trace on the generalized \(1\)-eigenspaces using finitely many Hecke powers. This is a linear algebra formulation of the isolation needed before [Inv], (5.5)–(5.6), p. 663. |
| `Langlands.GaloisRepresentation.HarrisAlgebraicClosureNormalizationStatement.{uV, 0, 0}` | The normalization in `Langlands.Galois.HarrisAlgebraicClosureNormalizationStatement` using the inverse of the avatar of the algebraic Hecke character of the transfer. | Published normalization statement. The avatar existence theorem `algebraicHeckeCharacterAvatar` is proved. | Takes Euler identities over \(\overline{\mathbf Q}_\ell\) before untwisting to `IsClozelAssociatedAt`. Clozel [Cl], (5.29)–(5.31), pp. 141–142, and §5.3, pp. 142–144. |

## Intended derivation

Fix a datum and a cohomological transfer \((K,j,\pi_f,\rho,U)\). Use the same
geometric inputs as `harrisEvenGeometricMultiplicityAssembly`. The Library proves
the six pullback tensor statements, the Picard and polarization comparisons,
`RelativeFiniteWeilTransitionStatement`, the rational profinite-integer adele
comparison and `TorsionFiniteEtaleStatement`. Apply the representability premise
to these inputs and the division condition to obtain `q`. Supply
`RelativeDualSchemeExistenceStatement` and `RelativeDualSchemeGeometryStatement`
by `relativeDualSchemeExistence` and `relativeDualSchemeGeometry`, and use
`cmSmallLevelRigidity` and `CMSmallLevelRigidityStatement.rigid` for the family
`hRigid`. These are the inputs for the trace and purity statements at the
smaller level \(U'\) given by isolation. The chart and CM section use the
signatures and the distinguished embedding of Harris [Ha], §§1–2,
pp. 79–80 and 88–89.

For the given \(\ell,\iota_\ell\), choose the place \(\lambda\) of \(K\) and the
continuous embedding \(f:K_\lambda\to\overline{\mathbf Q}_\ell\) extending
\(\iota_\ell\circ j\), as in `harrisMiddleDegreeGaloisReduction`. This gives the
embedding \(\iota_\ell^{-1}\circ f\) for reading traces and weights over
\(\mathbf C\). At the good rational primes, use the level splitting and
\(\pi_f\simeq\pi_{p_0}\otimes\pi^{p_0}\) from `harrisMiddleDegreeGoodPrimes`.
Away from the auxiliary prime, the refinement from \(U\) to \(U'\) affects
only the prime-to-\(p_0\) part of the level. This allows the transfer's
unramified matching at \(U\) and the trace at \(U'\) to use the same local
component. The matching clause of `IsClozelSimilitudeTransfer` gives the
right-frame polynomial \(P_v\in K[X]\) at \(v\mid p_0\).

The Lefschetz premise uses the count test at
`θ.comp (starRingEnd ℂ)` for the generic Frobenius at \(v_\theta\).
To use the transfer polynomial at \(v=v_\eta\), take
\(\theta=\eta\circ\mathrm{conj}\). Then the count test is at \(\eta\) and
the generic Frobenius is at the conjugate place \(\bar v\), by
`harrisPlace_conjugatedBase`. Use `sphericalBaseChangeExistence` for the
test datum and its base change. The real tests and regular orbital matching
supply the two orbital inputs, and
`sphericalHeckeTrace_eq_rootPowerSum_framePolynomialOf` identifies the
spherical trace for the test of degree \(j_0>0\) with the \(j_0\)-th root
power sum of \(P_v\). Apply the trace
premise to the single double cosets with nonzero coefficients in the
isolating Hecke powers and extend the equality by linearity to their
complex coefficients. The matching of the scalar embeddings permits the
same Hecke operator over \(\overline{\mathbf Q}_\ell\) on the level cohomology.
Its generalized \(1\)-eigenspaces are Galois stable because the Hecke
operator commutes with the Galois action. Use the bounded isolated-trace
lemma with \(\Lambda=\{1\}\) and the powers of geometric Frobenius as the
commuting operators. With \(d\) the sum of the dimensions of the level
cohomology spaces in the trace, it uses the powers with \(d<m\le 2d+1\).
[Count test in ordinary coordinates](../../../../notes/harris/kottwitz-count-target-test-comparison.md)

The isolated traces give the alternating Frobenius polynomial identity of
the form [Inv], (5.6) and (6.1), pp. 663–664. Taking \(N\) copies clears the
positive denominator from the packet average, with signed multiplicity
\((-1)^r|\ker^1(\mathbf Q,G)|e\). Positivity of the copy factor uses the
finite Hasse kernel with its trivial class, as in [JAMS], §§7–8,
pp. 393–394 and 398–400. The central scalar torus acts on the irreducible
algebraic coefficient by a single character \(t^\omega\). Purity in
degree \(i\) gives weight \(i+\omega\) on the isolated space.
The proved `weightSeparationStatement` then
separates the factors by weight. For the existence conclusion one can
take the direct sum in the parity of \(r\), with the copies just
described, to realize the mapped characteristic polynomial \(P_v^a\) at
\(\bar v\), with \(a=|\ker^1(\mathbf Q,G)|e>0\).
`cmHarrisKottwitzGoodReductionUnramified` supplies unramifiedness at good
places, which passes to these Galois-stable spaces. Conjugate the resulting
Galois action by a lift of the nontrivial automorphism of \(F/E\).
Precomposition with this automorphism of \(\operatorname{Gal}(\overline F/F)\)
transports inertia and geometric Frobenius at \(v\) to those at \(\bar v\).
The new action therefore realizes the polynomial at \(v\).

The exceptional rational primes form a finite union. It includes the
places excluded by transfer and good reduction, the level and local-component
conditions, \(\ell\) and the auxiliary prime, the exclusions for purity and
isolation, and the trace exclusions for the finitely many double cosets
in the required Hecke powers. Their inverse image among the finite places of
\(F\) is finite. For places outside it and away from the finite exceptional
set of the attached spectrum, the reverse of the polynomial gives the
Euler polynomial for geometric Frobenius. The normalization removes the
finite-place scalar \(\mu_v(\varpi_v)\) while retaining the factor
\(q_v^{r/2}\) on the Satake parameters. Thus the association uses the
cofinite quantifier of `IsClozelAssociatedAt`. [Cl], pp. 141–144.

## Sources

- [Inv] R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108 (1992), §§1 and 3–6, printed
  pp. 655–664. `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- [JAMS] R. E. Kottwitz, *Points on some Shimura varieties over finite
  fields*, J. Amer. Math. Soc. 5 (1992), §§5 and 7–8, printed pp. 389–394
  and 398–400. `kottwitz-1992-points-shimura-finite-fields`, SHA-256
  `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
- [Cl] L. Clozel, *Représentations galoisiennes associées aux représentations
  automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), end of §5.2
  and §5.3, printed pp. 141–144. `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
  [Published article](https://www.numdam.org/item/PMIHES_1991__73__97_0/)
- [Ha] M. Harris, *Supercuspidal representations in the cohomology of
  Drinfel'd upper half spaces*, Invent. Math. 129 (1997), §§1–2, printed
  pp. 79–80 and 88–89. `harris-1997-drinfeld-cohomology`, SHA-256
  `aea284b917442459028b710dbfd9ae537631490504f3bc6d54a1e76ee697e0d9`.
- [Weil II] P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52
  (1980), Corollaire 3.3.6, printed p. 206. `deligne-1980-weil-ii`, SHA-256
  `99d3c62a83fd9fb41af17d165e4a63d7120a7edf3c5c4a409fa50f2e64b1cd20`.
- [BC] L. Clozel, *The fundamental lemma for stable base change*, Duke
  Math. J. 61 (1990), Theorem 1.1, printed p. 256.
  `clozel-1990-fundamental-lemma-stable-base-change`, SHA-256
  `05ca039ff13a9b502d218e542e582ff192d6d46ba34546623bef7d017f6800b8`.
- [Lab] J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le
  changement de base stable*, Duke Math. J. 61 (1990), §2, printed
  pp. 520–522. `labesse-1990-fonctions-elementaires`, SHA-256
  `ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
