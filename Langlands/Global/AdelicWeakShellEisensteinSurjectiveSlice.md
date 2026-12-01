# Surjective lower parameter maps in the slice identity of an Eisenstein series on a shell

In the proof of Lemma 7.2 (journal p. 26), Delorme writes the shell integral of a proper standard
parabolic \(Q\) through the normalized slices \([E(\lambda)^w_Q]_{M_Q,k}\) and
\([\Phi^w_Q]_{M_Q,k}\) (journal pp. 28–29), and applies the induction hypothesis, Theorem 7.1 for
\(M_Q\), "using \(K\)-finiteness" (journal p. 29). Lemma 7.2 is an estimate on bounded subsets of
the set \(H_c\) of imaginary parameters at which the summands of the regularized pairing are
analytic, a set containing the complement of a finite union of hyperplanes (journal p. 25). The
Library's form of the induction hypothesis (module `Langlands.Global.AdelicLowerInductionEstimate`)
compares the lower pairings at parameters in open dense generic sets of the Levi parameters, and
the weak constant term (4.3) (journal p. 16),
\[
(E^P(\cdot,\varphi,\lambda))^w_Q=\sum_{s\in W(P,Q)}E^Q_{Q_s}(\cdot,M(s,\lambda)\varphi,s\lambda),
\]
feeds it the parameters \(s\lambda\). For \(s\in W(P,Q)\) one has \(sM_Ps^{-1}\subseteq M_Q\)
(journal p. 7), so \(sM_Ps^{-1}=M_Q\cap sM_Ps^{-1}\) is the Levi factor of \(Q_s\), and
\(\lambda\mapsto s\lambda\) identifies the parameters of \(P\) with those of \(Q_s\). In
particular every imaginary parameter of \(Q_s\) is \(s\lambda\) for an imaginary \(\lambda\),
so a dense set of lower parameters pulls back to a dense set of parameters \(\lambda\).

The module `Langlands.Global.AdelicWeakShellEisensteinSlice` proves
`WeakShellEisensteinSliceStatement`: the normalized slices of a weak constant term \(\psi_x\) of
\(E(i\,\mathrm{eI}(x))\) along \(P_J\) are finite combinations
\(\sum_j\alpha(x,j,y,k)\,\mathrm{EL}_j(i\,\mathrm{eL}(\mathrm{yL}_j(x)))\) of continued Eisenstein
series of \(M_J\), with real-linear maps \(\mathrm{yL}_j\) in real coordinates. This module states
and proves `WeakShellEisensteinSurjectiveSliceStatement` (proved by
`weakShellEisensteinSurjectiveSlice`): the same statement with one more conclusion, that every
\(\mathrm{yL}_j\) is surjective. The statement is conditional in the same way: it assumes
`IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement` and
`EisensteinImaginaryContinuationStatement` as hypotheses, and it proves no analytic fact beyond
those three, the Library theorem `fullSourceBruhatSummandLowerContinuation` and its other Lean
hypotheses. The surjectivity is linear algebra on parameters. It does not assert that a function
\(u_0\) descending from the weak constant term exists.

In Lean the source parabolic \(P\) is the standard index `I`, the target \(Q\) is the standard
index `J` (not required to be proper), and the elements of \(W(P_I,P_J)\) are the full-source
indices `w` of standard Bruhat data `b` for `I` and `J`.

## Data and notation

The notation is that of the pages of `Langlands.Global.AdelicWeakShellEisensteinFactors` and
`Langlands.Global.AdelicWeakShellEisensteinSlice`, both of which this module imports. In brief: `F` is a number field, `G` an affine group scheme over `Spec F`
whose structure morphism is affine and locally of finite type, and `fam` a standard parabolic
family of `G` (connected reductivity of `G`, maximal split torus, relative roots, and standard
parabolics \(P_I\) with unipotent radicals `fam.U I`, Levi factors `fam.M I` and split components
`fam.A I`). `J` is a standard index; \(M=M_J\), \(P=P_J\), and \(j\) is the inclusion
\(M\to P\to G\). `low` is `fam.intrinsicStandardFamily J`, the standard parabolic family of
\(M\), with standard indices `L` and parabolics \(P^M_L\) = `(low).P L`.

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K` (compact,
  and \(P_0(\mathbb A)K=G(\mathbb A)\) for the minimal standard parabolic \(P_0\)); \(K_M\) =
  `K.comap (map F M G j)` and \(K_\infty\) = `K.comap (ofInfinite F G)`.
- `rho` is a matrix representation of `G`, `hsmooth` a smooth structure of relative dimension
  `d` on `G` and `hcalc` an adelic differential commutator for it (a proposition). On \(M\) the
  module uses `rho.restrict j`, `fam.leviSmooth J` and `adelicDifferentialCommutator_of_smooth F M
  (fam.leviSmooth J)`.
- `Y` is the quotient \(P(F)\backslash G(\mathbb A)^1\) by
  `parabolicRationalNormOneSubgroup (fam.p J)`, with quotient map `LeftCosetSpace.mk` from
  \(G(\mathbb A)^1\).
- `X` is `fam.relativeSimpleRoots J → ℝ`, and `e = fam.relativeSplitCoordinatesEquiv J` the
  coroot-coordinate chart of the relative positive split component of \(P\); \(a_y\) is the split
  point with coordinates `y`.
- `fam.characteristicShellCoordinates J hK ((r, (b, m)), k)` is the class in `Y` of
  \(r\,a_b\,j(m)\,k\), for \(r\) in the image of \(U_J(\mathbb A)\), \(b\) a relative positive
  split point, \(m\in M(\mathbb A)^1\) and \(k\in K\).
- \(\delta_P^{1/2}\) = `fam.halfModulus J`; `hm y` is its value at the split point with
  coordinates `y`.
- For `f : G(𝔸) → ℂ`, `y : X`, `k ∈ K` and \(m\in M(\mathbb A)\),
  `fam.normalizedRelativeLeviSlice y k f m` (module `Langlands.Global.AdelicNestedNormalizedPairing`)
  is \(\delta_P^{1/2}(a_y m)^{-1}f(a_y\,j(m)\,k)\); at `y = 0` it is Delorme's \([f]_{M_Q,k}(m)\)
  for \(Q=P\).
- `ComplexCharacterParameter F H` and `RealCharacterParameter F H` are the complex and real
  character parameters of \(H\), and `imaginaryParameter F H` is \(\mu\mapsto i\mu\).
- `IsSquareIntegrableInducedForm` says that a function lies in Delorme's space
  \(\mathcal A^2_P(G)\); `IsIwasawaCompact.eisensteinSeries φ λ` is the Eisenstein series
  \(E(\varphi,\lambda)\) (the unconditional sum of its terms, zero where they are not summable);
  `IsMeromorphicInCoordinatesOn f U` says that `f` is meromorphic in linear coordinates with domain
  of holomorphy \(U\); `ParabolicRootPresentation.IsRegularParameter hA hT R λ` is
  \(R\)-regularity for a root presentation, and `root[low, L]` in the Lean file is the root
  presentation that `low` gives for `L`.
- `fam.IsWeakConstantTerm hsmooth Kinf rho J Φ ψ`: \(\psi\) is the sum of the terms with unitary
  exponents in an automorphic exponent decomposition of the constant term of \(\Phi\) along \(P\)
  (Definition 3.7, journal p. 13).

## The statement

`WeakShellEisensteinSurjectiveSliceStatement fam J hK rho hsmooth hcalc` has exactly the
hypotheses of `WeakShellEisensteinSliceStatement fam J hK rho hsmooth hcalc` (and of
`WeakShellEisensteinFactorsStatement`):

1. `IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement`
   (Delorme (4.3)) and `EisensteinImaginaryContinuationStatement`, each for all its data;
2. `IsClosedSubgroup rho` (a closed matrix embedding);
3. `IsMaximalCompactSubgroup F G K`, and for every standard index `L` of `fam` the preimage of `K`
   in \(M_L(\mathbb A)\) is a maximal compact subgroup of \(M_L(\mathbb A)\);
4. `hKM : IsIwasawaCompact ((low).p (low).bot) KM`;
5. a standard index `I` and \(\varphi\) with `IsSquareIntegrableInducedForm K hK.isCompact rho
   hsmooth hcalc (fam.p I) (fam.iU I) (fam.l I) φ`;
6. `hKI : IsIwasawaCompact (fam.p I) K`;
7. a root presentation `r` of \(P_I\) with its Levi and split component in the family, whose
   maximal split torus is a subgroup (`Mono`), whose relative Weyl group is finite (`Fintype`) and
   whose split component maps injectively to that torus (`Mono`), together with `hA`, `hT`: the
   split component of `I` and the torus of `r` are split tori;
8. `E` and a set `DE` of complex parameters of \(P_I\) with: `DE` contains the imaginary axis;
   every \(\lambda\mapsto E(\lambda)(g)\) is meromorphic in coordinates with domain `DE`; and there
   is \(R\) with \(E(\lambda)=E(\varphi,\lambda)\) for every `r`-regular \(\lambda\) beyond \(R\);
9. a real-linear isomorphism `eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P I)`, and for
   every index `L` of `low` a real-linear isomorphism `eL L` from `Fin (nL L) → ℝ` to the real
   parameters of \(P^M_L\) and a complex-linear isomorphism `ecL L` from `Fin (nL L) → ℂ` to its
   complex parameters, with `ecL L (fun i => z i * I) = imaginaryParameter (eL L z)` for all `z`.

Its conclusion: there are a finite type `Iu` and, for \(j\in\) `Iu`, an index `P j` of `low`, a
function `φL j` on \(M(\mathbb A)\), a family `EL j` of functions on \(M(\mathbb A)\) indexed by
the complex parameters of \(P^M_{P j}\), a set `DL j` of such parameters, a continuous real-linear
map `yL j : (Fin n → ℝ) →L[ℝ] (Fin (nL (P j)) → ℝ)`, coefficients
`α : (Fin n → ℝ) → Iu → X → K → ℂ` and functions `ψ : (Fin n → ℝ) → G(𝔸) → ℂ`, such that

- **(surjectivity)** every `yL j` is surjective: `∀ j, Function.Surjective (yL j)`;
- each `φL j` is a square-integrable inducing form of \(P^M_{P j}\) for \(K_M\) (with the
  compactness from `hKM`), `rho.restrict j`, `fam.leviSmooth J` and its commutator;
- each `DL j` contains the imaginary axis of \(P^M_{P j}\), every \(\mu\mapsto\) `EL j μ m` is
  meromorphic in coordinates with domain `DL j`, and there is \(R\) such that `EL j μ` is the
  Eisenstein series of `φL j` (formed with the Iwasawa coverage of \(K_M\) for \(P^M_{P j}\)
  deduced from `hKM`) for every \(\mu\) that is regular beyond \(R\) for `root[low, P j]`;
- for every `x`, `ψ x` is a weak constant term of \(E(i\,\mathrm{eI}(x))\) along \(P\):
  `fam.IsWeakConstantTerm hsmooth Kinf rho J (E (imaginaryParameter (eI x))) (ψ x)`;
- for every `x` and `j`, \((y,k)\mapsto\alpha(x,j,y,k)\) is continuous on `X × K`;
- for every bounded set \(B_0\subseteq\mathbb R^n\) there is \(C\ge0\) with
  \(\lvert\alpha(x,j,y,k)\rvert\le C\) for all \(x\in B_0\), all `j`, `y` and `k`;
- **(full slice identity)** for every `x`, `y : X`, \(k\in K\) and every
  \(m\in M(\mathbb A)\),
  \[
  \texttt{fam.normalizedRelativeLeviSlice y k (ψ x)}\,(m)=\sum_{j}\alpha(x,j,y,k)\,
  \mathrm{EL}_j\bigl(\mathrm{ecL}_{P j}(i\,\mathrm{yL}_j(x))\bigr)(m),
  \]
  where \(\mathrm{ecL}_{P j}(i\,\mathrm{yL}_j(x))\) = `ecL (P j) (fun i => yL j x i * I)`, the
  imaginary parameter of \(P^M_{P j}\) with real coordinates \(\mathrm{yL}_j(x)\);
- for every `x` and every `u₀ : Y → ℂ` with \(u_0(P(F)h)=\psi_x(h)\) for all
  \(h\in G(\mathbb A)^1\): \(u_0\) takes the same value at the shell coordinates
  \(((r,(b,m)),k)\) and \(((1,(b,m)),k)\) for all `r`, `b`, `m`, `k`, and for all `y : X`,
  \(k\in K\) and \(m\in M(\mathbb A)^1\),
  \[
  u_0\bigl(((1,(e^{-1}y,m)),k)\bigr)=\delta_P^{1/2}(a_{e^{-1}y})\sum_{j}\alpha(x,j,y,k)\,
  \mathrm{EL}_j\bigl(\mathrm{ecL}_{P j}(i\,\mathrm{yL}_j(x))\bigr)(m).
  \]

All clauses but the first are those of `WeakShellEisensteinSliceStatement`; the module checks
this in Lean with `weakShellEisensteinSliceStatement_of_surjectiveSlice`, which derives
`WeakShellEisensteinSliceStatement fam J hK rho hsmooth hcalc` from
`WeakShellEisensteinSurjectiveSliceStatement fam J hK rho hsmooth hcalc` by dropping the
surjectivity clause and keeping all other data. The data `Iu`, `P`,
`φL`, `EL`, `DL`, `yL`, `α` and `ψ` depend on \(\varphi\), `E` and the data above, not on `u₀`.
Since a surjective linear map between finite-dimensional real spaces is open, the preimage under
`yL j` of an open dense set of lower coordinates is open and dense; the statement itself asserts
only the surjectivity.

## Proof

`weakShellEisensteinSurjectiveSlice` repeats the construction of `weakShellEisensteinSlice` (see
the page of `Langlands.Global.AdelicWeakShellEisensteinSlice`): Iwasawa coverage for the minimal
parabolic from `hK`; standard Bruhat data `b` for `I` and `J`; the weak Bruhat expansion (4.3)
gives meromorphic families \(\mathrm{term}_w\), one for each full-source index `w` of `b`, whose
sum at an imaginary \(\lambda\) is a weak constant term of \(E(\lambda)\) along \(P\); the Library
theorem `fullSourceBruhatSummandLowerContinuation` gives, for each `w`, finitely many
square-integrable inducing forms \(v_{w,a}\) of the parabolic \(P^M_{L_w}\) of \(M\), where
\(L_w\) = `fam.intrinsicStandardIndex J (b.targetIndex w)`, coefficients, the continued slice
identity at every point of \(M(\mathbb A)\), and the fact that the complex-linear map
\(\mu_w\) (Weyl transport `b.transportedParameter w` followed by the intrinsic identification
`fam.intrinsicNestedParameterEquiv`) maps imaginary parameters to imaginary parameters;
`EisensteinImaginaryContinuationStatement` gives continuations \(E_{w,a}\) of the lower Eisenstein
series. With \(T_w\) the real-linear map with \(i\,T_w(\nu)=\mu_w(i\nu)\), the maps are
\(\mathrm{yL}_{(w,a)}=\mathrm{eL}_{L_w}^{-1}\circ T_w\circ\mathrm{eI}\), and all clauses shared
with `WeakShellEisensteinSliceStatement` are proved exactly as in `weakShellEisensteinSlice`.

Surjectivity (`hTwSurj`, then `hyLSurj`). Let \(\nu\) be a real parameter of \(P^M_{L_w}\). The
complex parameter \(\lambda'\) of the target intersection parabolic \(P_{\mathrm{target}(w)}\)
with intrinsic identification \(i\nu\) has zero real part: \(i\nu\) has zero real part
(`parameterRealPart_imaginaryParameter`), and the intrinsic identification preserves and reflects
zero real part (`intrinsicNestedParameterEquiv_realPart_zero_iff`). Hence \(\lambda'=i\eta\) for a
real \(\eta\) (`exists_imaginaryParameter_of_realPart_eq_zero`). For a full-source index the real
Weyl transport `b.transportedRealParameter w` is bijective (`transportedRealParameter_bijective`),
so some real \(\mu\) is transported to \(\eta\). The complex transport of \(i\mu\) is \(i\eta\)
(`transportedParameter_imaginary`), so \(\mu_w(i\mu)=i\nu\), and \(T_w(\mu)=\nu\) because
`imaginaryParameter` is injective. Thus \(T_w\) is surjective, and for \(z\) in the lower
coordinates, \(x=\mathrm{eI}^{-1}(\mu)\) with \(T_w(\mu)=\mathrm{eL}_{L_w}(z)\) satisfies
\(\mathrm{yL}_{(w,a)}(x)=z\).
