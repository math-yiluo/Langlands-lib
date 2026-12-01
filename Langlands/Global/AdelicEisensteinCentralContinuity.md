# Central covariance and continuity of the characteristic pairing of an Eisenstein series

Theorem 7.1 of Delorme (journal pp. 25–26) compares, for the Eisenstein series
\(E(\lambda)=E(\varphi,\lambda)\) of a square-integrable inducing form and a test form \(\Phi\),
the integral
\[
\Omega^T_{P_0}(E(\lambda),\Phi)^Z=\int_{\mathcal C^G_T}E(\lambda)(x\exp Z)\,
  \overline{\Phi(x\exp Z)}\,dx
\]
over the characteristic region \(\mathcal C^G_T\) of the cutoff \(T\) with the regularized pairing
\(\omega^T_{P_0}(E(\lambda),\Phi)^Z\), for \(Z\in\mathfrak a_G\). The Library statement
`TruncationAnalyticAssemblyStatement` (module `Langlands.Global.AdelicTruncationAnalyticAssembly`)
derives the conclusion of Theorem 7.1 for a family \(E(\mathrm{ec}(ix))\) and \(\Phi\) from six
inputs. Two of them concern only the functions themselves and not the regularized pairing:

- the *central covariance*: the dependence on the central variable \(Z\) is through a scalar
  factor, \(E(\lambda)(g\exp Z)=a\,E(\lambda)(g)\) and \(\Phi(g\exp Z)=b\,\Phi(g)\) with
  \(\lvert a\bar b\rvert=1\) on the imaginary axis, and \(a\) depends holomorphically on the
  complex coordinates of \(\lambda\);
- the *continuity and integrability* of the characteristic pairing: \(x\mapsto\Omega^T\) is
  continuous, and the integrand is integrable on \(\mathcal C^G_T\).

This module proves both inputs for the continuation of the Eisenstein series of a
square-integrable inducing form of a standard parabolic and a logarithmically square-integrable
automorphic form, with no hypothesis beyond the data. Delorme does not state these two facts
separately.

## Data and notation

- `F` is a number field, `G` an affine group scheme over `Spec F` whose structure morphism is
  affine and locally of finite type, and `fam` a standard parabolic family of `G`; its fields give
  the connected reductivity of `G`, the maximal split torus `fam.T`, the relative roots and
  coroots, and the standard parabolics \(P_I\) = `fam.p I` with Levi factors \(M_I\) = `fam.M I`,
  indexed by the standard indices `Idx`.
- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K` (`K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\)); `C` is a choice of compact factors of `G` for
  the minimal parabolic, with compact subgroup `C.compactSubgroup`;
  `ArthurTruncation.IsRationalCovering C` is Delorme's pair of rational coverings (7.1) (journal
  p. 22). `T₀ : V fam.T` is the base point of the truncation.
- `rho : MatrixRepresentation G (Fin N)` is a matrix representation, `hsmooth` a smooth
  structure of relative dimension `d` on `G`, and `hcalc` an adelic differential commutator for
  it.
- \(\mathfrak A_G\) = `fam.positiveSplitComponent fam.top` is the positive split component of the
  centre; `fam.centralPoint z` is the corresponding point \(\exp Z\) of \(G(\mathbb A)\), and
  `fam.centralTranslate z f` is \(g\mapsto f(g\exp Z)\).
- `ComplexCharacterParameter F H` and `RealCharacterParameter F H` are the complex and real
  character parameters of \(H\); `imaginaryParameter F H` is \(\mu\mapsto i\mu\);
  `imaginarySlice x` is the point \((ix_j)_j\) of \(\mathbb C^n\) for \(x\in\mathbb R^n\).
  `parameterPower F H λ a` is the character \(a^\lambda\) of \(H(\mathbb A)\), and
  `fam.truncationCentralFactor P z λ` is `parameterPower F (fam.P P) λ` at a chosen point
  `fam.splitLift … z` of the positive split component of \(P_P\) with the same image in
  \(G(\mathbb A)\) as `z` (module `Langlands.Global.AdelicTruncationCentralCovariance`).
- `IsSquareIntegrableInducedForm K … (fam.p P) (fam.iU P) (fam.l P) φ` says that \(\varphi\) lies
  in Delorme's space \(\mathcal A^2_P(G)\) of the standard parabolic `fam.p P`: it is an
  automorphic function on \(P_P(F)U_P(\mathbb A)\backslash G(\mathbb A)\), equivariant under the
  split component of \(P_P\) (`IsSplitComponentEquivariant`), and square integrable, with the
  modulus weight, on \(K\) times the quotient `RestrictionSplitCentre.CanonicalQuotient F M` of
  the Levi factor.
  `hKP.eisensteinSeries φ λ` is the Eisenstein series \(E(\varphi,\lambda)\) (the unconditional sum
  of its terms, zero where they are not summable). `IsMeromorphicInCoordinatesOn f D` says that
  `f` is meromorphic in linear coordinates with domain of holomorphy `D`.
  `r.IsRegularParameter hA hT R λ` is \(R\)-regularity of \(\lambda\) for the root presentation
  `r`.
- `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ` says that \(\Phi\) is an
  automorphic form on \(G(F)\backslash G(\mathbb A)\) for the inverse image of `K` in
  \(G(\mathbb A_\infty)\) and `rho` (in particular continuous and left invariant under the
  rational points), that \(\Phi(ag)=a^{i\nu}\Phi(g)\) for some real character parameter \(\nu\) of
  `G` and every \(a\) in the canonical split centre, and that \(\Phi\,\sigma_{[G]}^{-m}\) is square
  integrable for some `m` (the remark before Lemma 7.10, journal p. 33).
- `QG` is the quotient \(G(F)\backslash G(\mathbb A)^1\) with Haar measure `QHaar`
  (`normOneRationalQuotientHaarMeasure F G`); `fam.truncationRegion hK C T₀ T` is the
  characteristic region \(\mathcal C^G_T\) in `QG`; `fam.truncatedPairingIntegrand z E Φ` is
  \(q\mapsto E(\dot q\exp Z)\overline{\Phi(\dot q\exp Z)}\) at the chosen representative
  \(\dot q\) = `Quotient.out q`, and `fam.truncatedPairing hK C T₀ T z E Φ` is its integral over
  the characteristic region (\(\Omega^T\)).

## The statement

**`EisensteinCentralContinuityStatement fam hK C rho hsmooth hcalc`** says: assume

1. `IsMaximalCompactSubgroup F G K` and `IsClosedSubgroup rho` (a closed matrix embedding);
2. `C.compactSubgroup = K` and `ArthurTruncation.IsRationalCovering C`;
3. a base point `T₀`, a standard index `P` and \(\varphi\) with
   `IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P)
   (fam.l P) φ`, and `hKP : IsIwasawaCompact (fam.p P) K`;
4. a root presentation `r` of `fam.p P` with its Levi and split component in the family, whose
   maximal split torus is a subgroup (`Mono`), whose relative Weyl group is finite (`Fintype`)
   and whose split component maps injectively to that torus (`Mono`), together with `hA`, `hT`:
   the split component of `fam.p P` and the torus of `r` are split tori;
5. `E : ComplexCharacterParameter F (fam.P P) → G(𝔸) → ℂ` and a set `DE` of parameters such that
   `DE` contains every imaginary parameter, every \(\lambda\mapsto E(\lambda)(g)\) is meromorphic
   in coordinates with domain `DE`, and there is \(R\) with \(E(\lambda)=E(\varphi,\lambda)\) for
   every `r`-regular \(\lambda\) beyond \(R\);
6. a complex-linear isomorphism `ec : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (fam.P P)`
   and a real-linear isomorphism `eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P P)` with
   `ec (imaginarySlice x) = imaginaryParameter F (fam.P P) (eI x)` for every `x`;
7. `Φ` with `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ`.

Then

- *(central covariance)* there are `a : 𝔄_G → (Fin n → ℂ) → ℂ` and `b : 𝔄_G → ℂ` such that for
  every `z`, `a z` is differentiable on all of \(\mathbb C^n\), and for every `x`,
  `fam.centralTranslate z (E (ec (imaginarySlice x))) = a z (imaginarySlice x) • E (ec
  (imaginarySlice x))`, `fam.centralTranslate z Φ = b z • Φ` and
  `‖a z (imaginarySlice x) * conj (b z)‖ = 1`;
- *(continuity and integrability)* for every `T : V fam.T` and every `z`, the function
  `x ↦ fam.truncatedPairing hK C T₀ T z (E (ec (imaginarySlice x))) Φ` is continuous on
  \(\mathbb R^n\), and for every `x` the function
  `fam.truncatedPairingIntegrand z (E (ec (imaginarySlice x))) Φ` is integrable on
  `fam.truncationRegion hK C T₀ T` for `QHaar`.

The theorem `eisensteinCentralContinuity` proves
`EisensteinCentralContinuityStatement fam hK C rho hsmooth hcalc`. The first conclusion is the
central input of `TruncationAnalyticAssemblyStatement` and the second contains its continuity
input (which is required there only for cutoffs regular above the threshold and for `z = 1`).
The statement makes no assumption on `P` (it may be `fam.top`) and none on the rank.

## The proof

- *Central covariance.* For every `x`, \(\lambda=\mathrm{ec}(ix)=i\,\mathrm{eI}(x)\) is an
  imaginary parameter, hence lies in `DE`. `centralTranslate_eisensteinContinuation` (using the
  split-component equivariance of \(\varphi\), part of `IsSquareIntegrableInducedForm`) gives
  `fam.centralTranslate z (E λ) = fam.truncationCentralFactor P z λ • E λ`; take
  `a z s = fam.truncationCentralFactor P z (ec s)`, which is entire in `s`
  (`differentiable_truncationCentralFactor`). The central character \(\nu\) of \(\Phi\) gives
  `fam.centralTranslate z Φ = parameterPower F G (imaginaryParameter F G ν) (fam.centralPoint z)
  • Φ` (`centralTranslate_of_unitary_centralCharacter`); take `b z` this number. Its norm is one
  because the real part of an imaginary parameter vanishes, and the norm of `a z` at
  `ec (imaginarySlice x) = i eI x` is one by `norm_truncationCentralFactor_imaginary`.
- *Compactness.* With `C.compactSubgroup = K` and the rational coverings, the characteristic
  region of every cutoff is compact (`ArthurTruncation.characteristicRegion_compact`).
- *Joint continuity.* `eisensteinImaginaryJointContinuityReduction` applied to the Library
  theorem `eisensteinJointRootHyperplane` gives `EisensteinImaginaryJointContinuityStatement`,
  hence continuity of \((x,g)\mapsto E(i\,\mathrm{eI}(x))(g)\) on \(\mathbb R^n\times G(\mathbb A)\);
  by `ec (imaginarySlice x) = i eI x` this is \((x,g)\mapsto E(\mathrm{ec}(ix))(g)\).
- *Invariance.* `eisensteinContinuation_leftRationalInvariant` (at the points
  \(i\,\mathrm{eI}(x)\in\) `DE`) shows that every \(E(\mathrm{ec}(ix))\) is left invariant under
  \(G(F)\); \(\Phi\) is continuous and left invariant under \(G(F)\) as an automorphic form.
- *Conclusion.* `characteristicPairingContinuity` (module
  `Langlands.Global.AdelicCharacteristicPairingContinuity`) gives, on the compact characteristic
  region, the continuity of the truncated pairing in `x` and the integrability of its integrand.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
[doi:10.1016/j.aim.2023.109107](https://doi.org/10.1016/j.aim.2023.109107): (7.1) (journal
p. 22); Theorem 7.1 and the integrals \(\Omega^T_{P_0}(E(\lambda),\Phi)^Z\) (journal pp. 25–26);
the remark before Lemma 7.10 (journal p. 33). The statement packages, for the inputs of
`TruncationAnalyticAssemblyStatement`, facts that Delorme uses without separate statement; its
formulation is derived content of this module.
