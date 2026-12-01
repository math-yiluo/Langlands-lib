# Factor decompositions of the weak constant term of an Eisenstein series on a proper shell

In the proof of Lemma 7.2 (journal p. 26), Delorme writes the shell integral of a proper standard
parabolic \(Q\) as an integral over the relative split shell and \(K\) of Levi pairings of the
functions \([E(\lambda)^w_Q]_{M_Q,k}\) and \([\Phi^w_Q]_{M_Q,k}\), where
\([\varphi]_{M_Q,k}(m)=e^{-\rho(H_Q(m))}\varphi(mk)\) (journal pp. 28–29). He then applies the
induction hypothesis, Theorem 7.1 for \(M_Q\), "using \(K\)-finiteness" (journal p. 29). This
module carries out the Eisenstein side of that step. By (4.3) (journal p. 16) the weak
constant term \(E(\varphi,\lambda)^w_Q\) is the sum over \(s\in W(P,Q)\) of the Eisenstein series
\(E^Q_{Q_s}(\cdot,M(s,\lambda)\varphi,s\lambda)\), where \(Q_s\subseteq Q\) is the standard
parabolic with Levi factor \(M_Q\cap sM_Ps^{-1}\) (journal p. 7), and by (4.1) (journal p. 16)
each normalized slice \([\cdot]_{M_Q,k}\) is an Eisenstein series of the Levi \(M_Q\) induced
from \(Q_s\cap M_Q\). With finite expansions of
\(M(s,\lambda)\varphi\) in square-integrable inducing forms, every function \(u_0\) on
\(P_Q(F)\backslash G(\mathbb A)^1\) that descends from the weak constant term is written, on the
shell of \(Q\), as the half-modulus of \(P_Q\) at the split point times a finite combination of
continued Eisenstein series of \(M_Q\), induced from fixed square-integrable forms, at imaginary
parameters depending real-linearly on the imaginary parameter of \(E\). The coefficients are
continuous in the split point and in \(k\), and bounded uniformly for the parameter in a bounded
set. The module also records that \(u_0\) is invariant under the unipotent radical in the shell
coordinates.

In Lean the parabolic is the standard index `J`; the statement does not require `J` to be
proper. The module states and proves
`WeakShellEisensteinFactorsStatement` (proved by `weakShellEisensteinFactors`), and proves the
lemmas `continuous_liftedRelativeSplitPoint`,
`continuous_parameterPower_liftedRelativeSplitPoint` and `normalizedRelativeLeviSlice_sum`. The
statement is conditional: it assumes `IntertwiningSquareIntegrableExpansionStatement`,
`EisensteinWeakBruhatConstantTermStatement` and `EisensteinImaginaryContinuationStatement` as
hypotheses, and it proves no analytic fact beyond those three, the Library theorem
`fullSourceBruhatSummandLowerContinuation` and its other Lean hypotheses. It does not assert that
a function \(u_0\) descending from the weak constant term exists.

## Data and notation

`F` is a number field and `G` an affine group scheme over `Spec F` whose structure morphism is
affine and locally of finite type (instances `IsAffineHom G.X.hom`, `IsAffine G.X.left`,
`LocallyOfFiniteType G.X.hom`). `fam` is a standard parabolic family of `G`: its fields give the
connected reductivity of `G`, the maximal split torus, the relative roots and coroots, and the
standard parabolics \(P_I\) with unipotent radicals \(U_I\) (`fam.U I`, included by
`fam.iU I`), Levi factors \(M_I\) (`fam.M I`, included by `fam.l I`) and split components \(A_I\)
(`fam.A I`, included by `fam.a I`), indexed by the standard indices. `J` is a standard index;
write \(M=M_J\), \(P=P_J\) and \(j\) for the inclusion \(M\to P\to G\). `low` is
`fam.intrinsicStandardFamily J`, the standard parabolic family of \(M\); its standard indices are
written `L`, with parabolics \(P^M_L\) = `(low).P L`.

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K`: `K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\) for the minimal standard parabolic \(P_0\).
  \(K_M\) = `K.comap (map F M G j)` is its preimage in \(M(\mathbb A)\), and \(K_\infty\) =
  `K.comap (ofInfinite F G)` its preimage in the infinite adelic points \(G(F_\infty)\).
- `rho : MatrixRepresentation G (Fin N)` is a matrix representation, `hsmooth` a smooth
  structure of relative dimension `d` on `G` and `hcalc` an adelic differential commutator for
  it. `AdelicDifferentialCommutator` is a proposition, so a hypothesis stated for `hcalc` is the
  same as one stated for `adelicDifferentialCommutator_of_smooth F G hsmooth`. On \(M\) the
  module uses the restricted representation `rho.restrict j`, the smooth structure
  `fam.leviSmooth J` and the commutator `adelicDifferentialCommutator_of_smooth F M
  (fam.leviSmooth J)`.
- `Y` is the quotient \(P(F)\backslash G(\mathbb A)^1\) by the subgroup
  `parabolicRationalNormOneSubgroup (fam.p J)` (the image of the norm-one rational points of
  \(P\)), and `LeftCosetSpace.mk` is the quotient map from \(G(\mathbb A)^1\).
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ`, and
  `e = fam.relativeSplitCoordinatesEquiv J` the coroot-coordinate chart of the relative positive
  split component `relativePositiveSubgroup j (fam.a J)` (positive points of \(A_J\) whose images
  lie in \(G(\mathbb A)^1\)).
- `fam.characteristicShellCoordinates J hK ((r, (b, m)), k)` is the class in `Y` of
  \(r\,a_b\,j(m)\,k\), for \(r\) in the image of \(U_J(\mathbb A)\) in \(G(\mathbb A)\) (the
  adelic points of the subgroup functor `SubgroupFunctor.range (fam.iU J ≫ fam.p J)`), \(b\) a
  relative positive split point with image \(a_b\) in \(G(\mathbb A)\), \(m\in M(\mathbb A)^1\)
  and \(k\in K\).
- \(\delta_P^{1/2}(x)\) = `fam.halfModulus J x` is the square root of the normalized idele norm of
  the adjoint determinant of \(x\in P(\mathbb A)\) on \(\mathrm{Lie}\,P\), a nonzero real number;
  `hm y` is its value at the split point `fam.relativeParabolicSplitPoint J ((e).symm y)`.
- For `f : G(𝔸) → ℂ`, `fam.normalizedRelativeLeviSlice y k f m` (module
  `Langlands.Global.AdelicNestedNormalizedPairing`) is
  \(\delta_P^{1/2}(a_y m)^{-1}f(a_y\,j(m)\,k)\), with \(a_y\) the split point with coordinates
  `y`; at `y = 0` it is Delorme's \([f]_{M_Q,k}(m)\) for \(Q=P\).
- For \(I\le J\), `fam.liftedRelativeSplitPoint hIJ y` is the split point with coordinates `y`,
  viewed in the positive split component of \(P_I\).
- The complex character parameters of a group \(H\) are `ComplexCharacterParameter F H`, the real
  ones `RealCharacterParameter F H`, and `imaginaryParameter F H` is the real-linear map
  \(\mu\mapsto i\mu\) from the real to the complex parameters. `parameterPower F H ν x` is the
  value \(x^{\nu}\) of a complex parameter at an adelic point.
- `IsSquareIntegrableInducedForm K _ rho hsmooth hcalc p iU l φ` says that \(\varphi\) lies in
  Delorme's space \(\mathcal A^2_P(G)\) for the parabolic `p` with radical `iU` and Levi `l`.
  `IsIwasawaCompact.eisensteinSeries φ λ` is the Eisenstein series \(E(\varphi,\lambda)\), the
  unconditional sum of its terms (zero where the family of terms is not summable).
- A scalar function on a complex vector space is meromorphic in linear coordinates with domain of
  holomorphy \(U\) (`IsMeromorphicInCoordinatesOn`) when the space is finite dimensional and, in
  every linear chart \(\mathbb C^n\simeq V\), the function is meromorphic with domain of
  holomorphy the preimage of \(U\); in particular it is holomorphic, hence continuous, on \(U\).
- `ParabolicRootPresentation.IsRegularParameter hA hT R λ` says that \(\lambda\) is
  \(R\)-regular for a root presentation: the positive definite form of the presentation,
  evaluated on the restriction of the real part of \(\lambda\) to the split component and on each
  root of the split component in the unipotent radical, exceeds \(R\). For an index `L` of
  `low`, `root[low, L]` in the Lean file is the root presentation that `low` gives for `L`; its
  regularity is taken with the split component of `L` and the maximal split torus of `low`.
- `fam.IsWeakConstantTerm hsmooth Kinf rho J Φ ψ`: \(\psi\) is the sum of the terms with unitary
  exponents in an automorphic exponent decomposition of the constant term of \(\Phi\) along \(P\)
  (Definition 3.7, journal p. 13). Such a \(\psi\) is automorphic on
  \(U(\mathbb A)M(F)\backslash G(\mathbb A)\) (`IsWeakConstantTerm.isAutomorphicOn`), in
  particular left invariant under the image of \(U(\mathbb A)\).

## The statements

`continuous_liftedRelativeSplitPoint`: for \(I\le Q\), the map sending `y` to the point of
\(P_I(\mathbb A)\) underlying `fam.liftedRelativeSplitPoint hIQ y` is continuous.

`continuous_parameterPower_liftedRelativeSplitPoint`: for \(I\le Q\) and a complex parameter
\(\nu\) of \(P_I\), the map \(y\mapsto\) `parameterPower F (fam.P I) ν` at that point is
continuous.

`normalizedRelativeLeviSlice_sum`: the normalized relative Levi slice of a finite sum of
functions on \(G(\mathbb A)\) is the sum of their slices, at every `y`, `k` and \(m\).

`WeakShellEisensteinFactorsStatement fam J hK rho hsmooth hcalc` says: assume

1. `IntertwiningSquareIntegrableExpansionStatement` (finite expansions of intertwining operators
   on square-integrable inducing forms), `EisensteinWeakBruhatConstantTermStatement` (Delorme
   (4.3)) and `EisensteinImaginaryContinuationStatement` (continuations of Eisenstein series with
   a domain of holomorphy containing the imaginary axis), each for all its data;
2. `IsClosedSubgroup rho` (a closed matrix embedding);
3. `IsMaximalCompactSubgroup F G K` (`K` is compact and maximal among compact subgroups of
   \(G(\mathbb A)\)), and for every standard index `L` of `fam` the preimage of `K` in
   \(M_L(\mathbb A)\) is a maximal compact subgroup of \(M_L(\mathbb A)\);
4. `hKM : IsIwasawaCompact ((low).p (low).bot) KM`: \(K_M\) is compact and covers
   \(M(\mathbb A)\) with the minimal parabolic of `low`;
5. a standard index `I` and \(\varphi\) with `IsSquareIntegrableInducedForm K hK.isCompact rho
   hsmooth hcalc (fam.p I) (fam.iU I) (fam.l I) φ`;
6. `hKI : IsIwasawaCompact (fam.p I) K` (\(P_I(\mathbb A)K=G(\mathbb A)\); the Eisenstein series
   is formed with it);
7. a root presentation `r` of \(P_I\) with its Levi and split component in the family, whose
   maximal split torus is a subgroup (`Mono`), whose relative Weyl group is finite (`Fintype`) and
   whose split component maps injectively to that torus (`Mono`), together with `hA`, `hT`: the
   split component of `I` and the torus of `r` are split tori;
8. `E` and a set `DE` of complex parameters of \(P_I\) with: `DE` contains the imaginary axis
   \(\{i\mu\}\); every \(\lambda\mapsto E(\lambda)(g)\) is meromorphic in coordinates with domain
   `DE`; and there is \(R\) with \(E(\lambda)=E(\varphi,\lambda)\) for every `r`-regular
   \(\lambda\) beyond \(R\);
9. a real-linear isomorphism `eI : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P I)`, and for
   every index `L` of `low` a real-linear isomorphism `eL L` from `Fin (nL L) → ℝ` to the real
   parameters of \(P^M_L\) and a complex-linear isomorphism `ecL L` from `Fin (nL L) → ℂ` to its
   complex parameters, with `ecL L (fun i => z i * I) = imaginaryParameter (eL L z)` for all `z`.

Then there are a finite type `Iu` and, for \(j\in\) `Iu`, an index `P j` of `low`, a function
`φL j` on \(M(\mathbb A)\), a family `EL j` of functions on \(M(\mathbb A)\) indexed by the
complex parameters of \(P^M_{P j}\), a set `DL j` of such parameters, a continuous real-linear map
`yL j : (Fin n → ℝ) →L[ℝ] (Fin (nL (P j)) → ℝ)`, coefficients `α : (Fin n → ℝ) → Iu → X → K → ℂ`
and functions `ψ : (Fin n → ℝ) → G(𝔸) → ℂ`, such that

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
- for every `x` and every `u₀ : Y → ℂ` with \(u_0(P(F)h)=\psi_x(h)\) for all
  \(h\in G(\mathbb A)^1\): \(u_0\) takes the same value at the shell coordinates
  \(((r,(b,m)),k)\) and \(((1,(b,m)),k)\) for all `r`, `b`, `m`, `k`, and for all `y : X`,
  \(k\in K\) and \(m\in M(\mathbb A)^1\),
  \[
  u_0\bigl(((1,(e^{-1}y,m)),k)\bigr)=\delta_P^{1/2}(a_{e^{-1}y})\sum_{j}\alpha(x,j,y,k)\,
  \mathrm{EL}_j\bigl(\mathrm{ecL}_{P j}(i\,\mathrm{yL}_j(x))\bigr)(m),
  \]
  where \(\mathrm{ecL}_{P j}(i\,\mathrm{yL}_j(x))\) = `ecL (P j) (fun i => yL j x i * I)`, the
  imaginary parameter of \(P^M_{P j}\) with real coordinates \(\mathrm{yL}_j(x)\).

The data `Iu`, `P`, `φL`, `EL`, `DL`, `yL`, `α` and `ψ` depend on \(\varphi\), `E` and the data
above, not on `u₀`. The identity is asserted on norm-one Levi points \(m\) only.

## Proof

- `continuous_liftedRelativeSplitPoint`: the map of adelic points of the closed immersion
  \(P_I\to G\) is a closed embedding, so continuity may be checked after composing with it. There
  the lifted point is the image of the split point of \(Q\), which is the composite of the
  continuous inverse chart `e⁻¹`, the subtype inclusion, the positive point map of \(A_Q\) and
  the maps of adelic points of \(M_Q\to P_Q\to G\).
- `continuous_parameterPower_liftedRelativeSplitPoint`: compose the previous lemma with the
  continuity of `parameterPower` in the point (`InducedInnerProductIntegrable.continuous_parameterPower`).
- `normalizedRelativeLeviSlice_sum`: the slice is a fixed scalar times an evaluation; unfold and
  distribute the scalar over the sum.
- `weakShellEisensteinFactors`. Iwasawa coverage for the minimal parabolic,
  `fam.indexOfSimpleRoots ∅`, follows from `hK` (`isIwasawaCompact_index`); fix standard Bruhat
  data `b` for `I` and `J` (`nonempty_standardBruhatConstantTermData`). The hypothesis
  `EisensteinWeakBruhatConstantTermStatement` gives, for each full-source index `w` of `b` (the
  elements of \(W(P_I,P_J)\)), meromorphic families \(\mathrm{term}_w\) on one domain
  \(D_{\mathrm{wb}}\) containing the imaginary axis, equal to the Bruhat summands
  `b.summand` on an `r`-regular region, with \(\sum_w\mathrm{term}_w(\lambda)\) a weak constant
  term of \(E(\lambda)\) along \(P\) at every imaginary \(\lambda\). For each `w` let \(L_w\) be
  the index `fam.intrinsicStandardIndex J (b.targetIndex w)` of `low`, and \(\mu_w\) the complex
  linear map from parameters of \(P_I\) to parameters of \(P^M_{L_w}\) (Weyl transport
  `transportedParameter` followed by `intrinsicNestedParameterEquiv`). The Library theorem
  `fullSourceBruhatSummandLowerContinuation`, applied with `IntertwiningSquareIntegrableExpansionStatement`,
  the maximality of \(K\) and \(K_M\), `hKM`, `IsClosedSubgroup rho` and \(\varphi\), gives a
  finite type \(\kappa_w\), square-integrable inducing forms \(v_{w,a}\) of \(P^M_{L_w}\),
  coefficients \(\mathrm{coeff}_{w,a}\) meromorphic in coordinates on a domain \(D_w\) containing
  the imaginary axis, continuous coefficients \(c_{w,a}\) on \(K\) bounded by \(C_w\), the fact
  that \(\mu_w\) maps imaginary parameters to imaginary parameters, and the continued slice
  identity: for every meromorphic family agreeing with the summand on a regular region and all
  meromorphic families agreeing with the Eisenstein series of the \(v_{w,a}\) on regular regions,
  at each common point of holomorphy \(\lambda\),
  \[
  \text{slice}_{y,k}(\mathrm{term}_w(\lambda))(m)=(s_w\lambda)(a_y)\sum_a
  \mathrm{coeff}_{w,a}(\lambda)\,c_{w,a}(k)\,E_{w,a}(\mu_w\lambda)(m),
  \]
  where \((s_w\lambda)(a_y)\) is `parameterPower` of the transported parameter at the lifted split
  point. `EisensteinImaginaryContinuationStatement`, applied to \(M\), the parabolic \(P^M_{L_w}\)
  with the presentation `root[low, L_w]`, the connected reductivity of \(M\) and the radical
  property from `low`, \(K_M\) with its coverage for \(P^M_{L_w}\), the restricted data, the
  maximality of \(K_M\), `isClosedSubgroup_leviRestrict` and the forms \(v_{w,a}\) enumerated by
  `Fin (card κ_w)` (`Fintype.equivFin`), gives continuations \(E_{w,a}\) with one domain
  \(D^L_w\) containing the imaginary axis.

  Since `imaginaryParameter` is injective (`imaginaryParameter_injective`) and \(\mu_w\) maps the
  imaginary axis into the imaginary axis, there is a real-linear map \(T_w\) of real parameters
  with \(i\,T_w(\nu)=\mu_w(i\nu)\) (`LinearEquiv.ofInjective` composed with a `codRestrict`). Set
  `Iu` the sigma type of the \(\kappa_w\), `P (w, a)` \(=L_w\), `φL (w, a)` \(=v_{w,a}\),
  `EL (w, a)` \(=E_{w,a}\), `DL (w, a)` \(=D^L_w\),
  \(\mathrm{yL}_{(w,a)}=\mathrm{eL}_{L_w}^{-1}\circ T_w\circ\mathrm{eI}\) (continuous, being linear
  on a finite-dimensional space), and, with \(\lambda_x=i\,\mathrm{eI}(x)\),
  \(\alpha(x,(w,a),y,k)=(s_w\lambda_x)(a_y)\,\mathrm{coeff}_{w,a}(\lambda_x)\,c_{w,a}(k)\) and
  \(\psi_x=\sum_w\mathrm{term}_w(\lambda_x)\).

  Square integrability, the domains, meromorphy and regular agreement of the `EL j` are those
  just obtained (the enumeration is undone by `Equiv.symm_apply_apply`); the weak constant term
  property is that of (4.3) at \(\lambda_x\). Continuity of \(\alpha\): the second lemma in `y`,
  a constant, and the continuity of \(c_{w,a}\) in `k`. Bound: \((s_w\lambda_x)(a_y)\) has norm
  one (`norm_splitWeylCharacter_imaginary`, since \(\lambda_x\) is imaginary); the map
  \(x\mapsto\mathrm{coeff}_{w,a}(\lambda_x)\) is continuous on all of \(\mathbb R^n\)
  (`BoundedWavePacket.isOpen_and_continuousOn_of_isMeromorphicInCoordinatesOn`, as
  \(D_w\) contains the imaginary axis), hence bounded by some \(C_{(w,a)}\) on the compact closure of
  \(B_0\); and \(\lvert c_{w,a}\rvert\le C_w\). So
  \(C=\sum_{(w,a)}\max(C_{(w,a)},0)\max(C_w,0)\) works. Radical invariance: the lemma
  `characteristicShellCoordinates_radical_invariant` of the module
  `Langlands.Global.AdelicWeakShellTestFactors`, with the left invariance of \(\psi_x\) under
  \(U(\mathbb A)\) from `IsWeakConstantTerm.isAutomorphicOn`. Decomposition: by
  `characteristicShellCoordinates_eq_halfModulus_mul_slice` (same module) and
  `normalizedRelativeLeviSlice_eq_slice_zero`, \(u_0\) at \(((1,(e^{-1}y,m)),k)\) is
  \(\delta_P^{1/2}(a_{e^{-1}y})\) times the slice of \(\psi_x\) at `y`, `k`, \(m\); by
  `normalizedRelativeLeviSlice_sum` and `Fintype.sum_sigma` it suffices to compare, for each
  `w`, the slice of \(\mathrm{term}_w(\lambda_x)\) with the sum over \(a\in\kappa_w\). The
  continued slice identity applies at \(\lambda_x\): \(\lambda_x\) lies in \(D_{\mathrm{wb}}\)
  and in \(D_w\), and \(\mu_w\lambda_x\) is imaginary, hence in \(D^L_w\). Finally
  \(\mathrm{ecL}_{L_w}(i\,\mathrm{yL}_{(w,a)}(x))=i\,\mathrm{eL}_{L_w}(\mathrm{yL}_{(w,a)}(x))
  =i\,T_w(\mathrm{eI}(x))=\mu_w\lambda_x\), and the two sides agree after distributing
  \((s_w\lambda_x)(a_y)\) over the sum.

## Source

Patrick Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107, [doi:10.1016/j.aim.2023.109107](https://doi.org/10.1016/j.aim.2023.109107): (4.1) and
(4.3) (journal p. 16); Definition 3.7 (journal p. 13); Theorem 7.1 (journal p. 25) and
Lemma 7.2 (journal p. 26); the functions \([\varphi]_{M_Q,k}\) after (7.23) and the use of
\(K\)-finiteness with the induction hypothesis (journal pp. 28–29). The analytic inputs are the
hypotheses `IntertwiningSquareIntegrableExpansionStatement`,
`EisensteinWeakBruhatConstantTermStatement` and `EisensteinImaginaryContinuationStatement`, whose
own pages give their sources. Delorme uses the finite decomposition of the Eisenstein side in one
sentence; the shell-coordinate form, the real-linear dependence of the lower parameters, the radical
invariance and the bounds of the coefficients are the derived content of this module.
