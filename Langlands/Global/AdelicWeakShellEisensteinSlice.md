# The slice identity of the weak constant term of an Eisenstein series on a shell

In the proof of Lemma 7.2 (journal p. 26), Delorme writes the shell integral of a proper standard
parabolic \(Q\) through the normalized slices \([E(\lambda)^w_Q]_{M_Q,k}\) and
\([\Phi^w_Q]_{M_Q,k}\), where \([\varphi]_{M_Q,k}(m)=e^{-\rho(H_Q(m))}\varphi(mk)\) (journal
pp. 28–29), and applies the induction hypothesis, Theorem 7.1 for \(M_Q\), "using
\(K\)-finiteness" (journal p. 29). That step uses weak constant terms of the slices along
parabolics of \(M_Q\), and a weak constant term (Definition 3.7, journal p. 13) is a property of a
function on all of \(M_Q(\mathbb A)\). The module `Langlands.Global.AdelicWeakShellEisensteinFactors`
writes the slice of the weak constant term \(E(\varphi,\lambda)^w_Q\) as a finite combination of
continued Eisenstein series of \(M_Q\) at norm-one Levi points only. This module proves the same
combination as an identity of functions on all of \(M_Q(\mathbb A)\).

As there, the combination comes from (4.3) (journal p. 16): the weak constant term is the sum over
\(s\in W(P,Q)\) of the Eisenstein series \(E^Q_{Q_s}(\cdot,M(s,\lambda)\varphi,s\lambda)\), where
\(Q_s\subseteq Q\) is the standard parabolic with Levi factor \(M_Q\cap sM_Ps^{-1}\) (journal
p. 7), and by (4.1) (journal p. 16) each normalized slice \([\cdot]_{M_Q,k}\) is an Eisenstein
series of the Levi \(M_Q\) induced from \(Q_s\cap M_Q\); finite expansions of
\(M(s,\lambda)\varphi\) in square-integrable inducing forms give the finite combination.

In Lean the parabolic is the standard index `J`; the statement does not require `J` to be proper.
The module states and proves `WeakShellEisensteinSliceStatement` (proved by
`weakShellEisensteinSlice`). The statement is conditional: it assumes
`IntertwiningSquareIntegrableExpansionStatement`, `EisensteinWeakBruhatConstantTermStatement` and
`EisensteinImaginaryContinuationStatement` as hypotheses, and it proves no analytic fact beyond
those three, the Library theorem `fullSourceBruhatSummandLowerContinuation` and its other Lean
hypotheses. It does not assert that a function \(u_0\) descending from the weak constant term
exists.

## Data and notation

The notation is that of the page of `Langlands.Global.AdelicWeakShellEisensteinFactors`, which
this module imports. In brief: `F` is a number field, `G` an affine group scheme over `Spec F`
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

`WeakShellEisensteinSliceStatement fam J hK rho hsmooth hcalc` has exactly the hypotheses of
`WeakShellEisensteinFactorsStatement fam J hK rho hsmooth hcalc`:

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

All clauses but the full slice identity are those of `WeakShellEisensteinFactorsStatement`. The
data `Iu`, `P`, `φL`, `EL`, `DL`, `yL`, `α` and `ψ` depend on \(\varphi\), `E` and the data above,
not on `u₀`. With the full slice identity, the normalized slice of `ψ x` at `y` and `k` equals,
as a function on \(M(\mathbb A)\), `∑ j, α x j y k • EL j (ecL (P j) (fun i => yL j x i * I))`.

## Proof

`weakShellEisensteinSlice` repeats the construction of `weakShellEisensteinFactors` (see the page
of `Langlands.Global.AdelicWeakShellEisensteinFactors`): Iwasawa coverage for the minimal
parabolic from `hK`; standard Bruhat data `b` for `I` and `J`; the weak Bruhat expansion (4.3)
gives meromorphic families \(\mathrm{term}_w\), one for each full-source index `w` of `b`, whose
sum at an imaginary \(\lambda\) is a weak constant term of \(E(\lambda)\) along \(P\); the Library
theorem `fullSourceBruhatSummandLowerContinuation` gives, for each `w`, finitely many
square-integrable inducing forms \(v_{w,a}\) of the parabolic \(P^M_{L_w}\) of \(M\), coefficients
\(\mathrm{coeff}_{w,a}\) and \(c_{w,a}\), and the continued slice identity of
\(\mathrm{term}_w(\lambda)\) at every point of \(M(\mathbb A)\);
`EisensteinImaginaryContinuationStatement` gives continuations \(E_{w,a}\) of the Eisenstein
series of the \(v_{w,a}\) with a domain containing the imaginary axis; and the same `Iu` (the
sigma type of the index types \(\kappa_w\)), `P`, `φL`, `EL`, `DL`, `yL`, `α` and
\(\psi_x=\sum_w\mathrm{term}_w(\lambda_x)\), \(\lambda_x=i\,\mathrm{eI}(x)\), are chosen.

Before the existential is filled, the full slice identity is proved for arbitrary
\(m\in M(\mathbb A)\): by `normalizedRelativeLeviSlice_sum` and `Fintype.sum_sigma` it suffices to
compare, for each `w`, the slice of \(\mathrm{term}_w(\lambda_x)\) at \(m\) with the sum over
\(a\in\kappa_w\); the continued slice identity of `fullSourceBruhatSummandLowerContinuation`
holds at every point of \(M(\mathbb A)\) and applies at \(\lambda_x\) (which lies in the domains
of the \(\mathrm{term}_w\) and of the \(\mathrm{coeff}_{w,a}\), while its image \(\mu_w\lambda_x\)
is imaginary, hence in the domain of the \(E_{w,a}\)); finally
\(\mathrm{ecL}_{L_w}(i\,\mathrm{yL}_{(w,a)}(x))=\mu_w\lambda_x\) (`hyL`), and the two sides agree
after distributing the parameter power at the lifted split point over the sum. The clauses shared
with `WeakShellEisensteinFactorsStatement` are proved as in `weakShellEisensteinFactors`, except
the decomposition of \(u_0\): by `characteristicShellCoordinates_eq_halfModulus_mul_slice` (module
`Langlands.Global.AdelicWeakShellTestFactors`) and `normalizedRelativeLeviSlice_eq_slice_zero`,
\(u_0\) at \(((1,(e^{-1}y,m)),k)\) is \(\delta_P^{1/2}(a_{e^{-1}y})\) times the slice of
\(\psi_x\) at `y`, `k` and \(m\), and the full slice identity at the point \(m\) of
\(M(\mathbb A)^1\) finishes the proof.
