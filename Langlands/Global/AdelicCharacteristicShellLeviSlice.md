# The shell Levi function as a combination of lower truncated pairing integrands

In the proof of Lemma 7.2 (journal p. 26), Delorme writes the shell integral
\(I_Q^w(T,\lambda)^Z\) for a proper standard parabolic \(Q\) as an integral over
\(\mathfrak a_Q^{G,++}(T+S,T)\times K\) of Levi pairings
\[
\Omega^{T}_{P_0\cap M_Q}\bigl([E(\lambda)^w_Q]_{M_Q,k},[\Phi^w_Q]_{M_Q,k}^{X+Z}\bigr),
\qquad [\varphi]_{M_Q,k}(m)=e^{-\rho(H_Q(m))}\varphi(mk),
\]
(journal pp. 28–29). He then applies Theorem 7.1 for \(M_Q\) (the induction hypothesis) to these
pairings, "using \(K\)-finiteness" (journal p. 29). This module uses that step in the following
form, which it takes as a hypothesis: each normalized Levi slice
\(m\mapsto[\varphi]_{M_Q,k}(\exp(X)\,m)\) on norm-one Levi points is a finite combination of fixed
functions on \(M_Q(\mathbb A)\), with coefficients depending on the central point \(\exp(X)\) and
on \(k\) and of polynomial growth in \(X\), so that the lower theorem can be applied to the fixed
functions.

From such decompositions of the two normalized Levi slices the module derives (i) a finite
decomposition of the normalized shell Levi function of the product \(u\,\overline v\) into lower
truncated pairing integrands and (ii) polynomial bounds, in the coroot coordinates of the split
point, for the coefficients of this decomposition. This is the form in which a bound of the
shell Levi integral by lower truncation comparisons, term by term, can be applied. The module
does not prove the slice decompositions: they and their coefficient bounds are hypotheses of
`ShellLeviSliceDecompositionStatement`.

It states and proves `ShellLeviSliceDecompositionStatement` (proved by
`shellLeviSliceDecomposition`), and proves the lemmas `star_halfModulus`,
`normalizedRelativeLeviSlice_of_mem_normOne`, `normalizedCharacteristicShellLeviFunction_mk`,
`normalizedCharacteristicShellLeviFunction_eq_slice`,
`normalizedCharacteristicShellLeviFunction_eq_sum`, `exists_norm_log_relativeSplit_le` and
`exists_shellCoefficient_bound`. Besides the standing data listed below, each result assumes
only the hypotheses written in its statement.

## Data and notation

`F` is a number field and `G` an affine group scheme over `Spec F` whose structure morphism is
affine and locally of finite type (instances `IsAffineHom G.X.hom`, `IsAffine G.X.left`,
`LocallyOfFiniteType G.X.hom`). `fam` is a standard parabolic family of `G`: its fields give the
connected reductivity of `G`, the maximal split torus, the generic cocharacter, the relative
roots and coroots, and the standard parabolics \(P_I\) with Levi factors \(M_I\), split
components \(A_I\) and their inclusions `fam.a I : A_I → M_I`, indexed by the standard indices.
`J` is a standard index; write \(M=M_J\) = `fam.M J` and \(P=P_J\). No closed matrix embedding,
maximal compactness or nonemptiness of `J` is assumed anywhere in the module.

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K`: `K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\) for the minimal standard parabolic \(P_0\). It
  enters through the shell coordinates.
- `Y` is the quotient \(P(F)\backslash G(\mathbb A)^1\) by the subgroup
  `parabolicRationalNormOneSubgroup (fam.p J)` (the image of the norm-one rational points of
  \(P\)), and `LeftCosetSpace.mk` is the quotient map from \(G(\mathbb A)^1\).
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ` with the sup norm, and
  `e = fam.relativeSplitCoordinatesEquiv J` is the coroot-coordinate chart of the relative
  positive split component: positive points of \(A_J\) whose images in \(G(\mathbb A)\) lie in
  \(G(\mathbb A)^1\), identified with `X` through the projected simple coroots.
  `fam.relativeSplitAdelicPoint J y` is the image \(a_y\in G(\mathbb A)\) of the split point
  with coordinates `y`.
- `Z = intrinsicSubgroup F (fam.A J)` is the positive subgroup of the adelic points of
  \(A_J\) (points whose every algebraic character takes values in the scalar-positive idele
  subgroup), and
  `pt = positivePointMap F M (fam.A J) (fam.a J)` maps it into \(M(\mathbb A)\). For
  `y : X`, `((e).symm y).val` is the element of `Z` underlying the split point with coordinates
  `y`; it is written \(z_y\) below.
- For `f : G(𝔸) → ℂ`, `y : X`, `k ∈ K` and `m ∈ M(𝔸)`,
  `fam.normalizedRelativeLeviSlice y k f m` (module
  `Langlands.Global.AdelicNestedNormalizedPairing`) is
  \(\delta_P^{1/2}(a_y\,m)^{-1} f(a_y\,m\,k)\), where \(\delta_P^{1/2}(x)=x^{\rho_P}\) =
  `fam.halfModulus J x` is the square root of the normalized idele norm of the adjoint
  determinant of \(x\) on \(\mathrm{Lie}\,P\) (a positive real number), \(a_y m\) is read in
  \(P(\mathbb A)\), and \(m\) is viewed in \(G(\mathbb A)\) through \(M\to P\to G\). At `y = 0`
  (where \(a_0=1\)) this is the Levi function \([f]_{M_Q,k}(m)=e^{-\rho(H_Q(m))}f(mk)\) of journal
  p. 29 for \(Q=P\), and `normalizedRelativeLeviSlice_eq_slice_zero` (module
  `Langlands.Global.AdelicWeakLeviInductionTests`) identifies the slice at `y` with the slice at
  `0` evaluated at \(\mathrm{pt}(z_y)\,m\).
- For `f : Y → ℂ`, `b` a relative positive split point and `k ∈ K`,
  `fam.normalizedCharacteristicShellLeviFunction J hK f b k` (module
  `Langlands.Global.AdelicCharacteristicShellIntegral`) is the function on the norm-one rational
  Levi quotient \(M(F)\backslash M(\mathbb A)^1\) whose value at the class of a norm-one point
  `m` is \(\delta_P^{1/2}(b)^{-2}\) times `f` at the class in `Y` of \(b\,m\,k\) (the shell
  coordinates \(((1,(b,m)),k)\)).
- `low = fam.intrinsicStandardFamily J` is the standard parabolic family of \(M\) (module
  `Langlands.Global.AdelicIntrinsicStandardFamily`). For \(\varphi,\Phi\) on \(M(\mathbb A)\),
  `(low).truncatedPairingIntegrand 1 φ Φ` (module
  `Langlands.Global.AdelicTruncatedEisensteinPairing`) is the function on
  \(M(F)\backslash M(\mathbb A)^1\) whose value at `q` is
  \(\varphi(\dot q)\overline{\Phi(\dot q)}\), where \(\dot q\) = `Quotient.out q` is the chosen
  representative of `q` in \(M(\mathbb A)^1\) (the central translate by the unit `1` is the
  identity).
- `eA : (fam.A J).toGrp ≅ splitTorus … (ULift (Fin r))` is a splitting of \(A_J\) with `r`
  coordinates, and `logA = positiveLogCoordinateEquiv F (fam.A J) (ULift (Fin r)) eA` (module
  `Langlands.Global.AdelicSplitCenterHaar`) is the resulting continuous group isomorphism from
  `Z` onto the real vector space `ULift (Fin r) → ℝ` (written multiplicatively): the normalized
  logarithms of the coordinate characters. \(\lVert\log z\rVert\) denotes the sup norm of
  `(logA z).toAdd`.

## The statement

`ShellLeviSliceDecompositionStatement fam J hK` says: let `eA` be a splitting of \(A_J\) as above,
`Ia`, `Ib` finite types, `B₀` a set of parameters `x : Fin n → ℝ`, `f : (Fin n → ℝ) → G(𝔸) → ℂ`,
`g : G(𝔸) → ℂ`, `u₀ : (Fin n → ℝ) → Y → ℂ`, `v₀ : Y → ℂ`, coefficients
`wf : (Fin n → ℝ) → Ia → Z → K → ℂ` and `wg : Ib → Z → K → ℂ`, functions
`φ : (Fin n → ℝ) → Ia → M(𝔸) → ℂ` and `Φ : Ib → M(𝔸) → ℂ`, and constants `Cf`, `Cg`, `Df`,
`Dg` with \(C_f\ge0\). Assume:

1. *descent*: for \(x\in B_0\) and \(h\in G(\mathbb A)^1\),
   \(u_{0,x}(P(F)h)=f_x(h)\), and \(v_0(P(F)h)=g(h)\) for all \(h\in G(\mathbb A)^1\);
2. *slice decompositions*: for \(x\in B_0\), all \(z\in Z\), \(k\in K\) and norm-one
   \(m\in M(\mathbb A)^1\),
   \[
   \text{normalizedRelativeLeviSlice}\ 0\ k\ f_x\ (\mathrm{pt}(z)\,m)
     =\sum_{a\in Ia} wf_{x,a}(z,k)\,\varphi_{x,a}(m),
   \]
   and for all `z`, `k`, `m`,
   \(\text{normalizedRelativeLeviSlice}\ 0\ k\ g\ (\mathrm{pt}(z)\,m)
     =\sum_{b\in Ib} wg_b(z,k)\,\Phi_b(m)\);
3. *coefficient bounds*: \(\lvert wf_{x,a}(z,k)\rvert\le C_f(1+\lVert\log z\rVert)^{D_f}\) for
   \(x\in B_0\) and all `a`, `z`, `k`, and
   \(\lvert wg_b(z,k)\rvert\le C_g(1+\lVert\log z\rVert)^{D_g}\) for all `b`, `z`, `k`.

Then:

- for \(x\in B_0\), every `y : X`, \(k\in K\) and every point `q` of
  \(M(F)\backslash M(\mathbb A)^1\),
  \[
  \text{normalizedCharacteristicShellLeviFunction}\ (u_{0,x}\overline{v_0})\ (e^{-1}y)\ k\ q
  =\sum_{(a,b)\in Ia\times Ib} wf_{x,a}(z_y,k)\,\overline{wg_b(z_y,k)}\;
    \varphi_{x,a}(\dot q)\,\overline{\Phi_b(\dot q)},
  \]
  the last factor being `(low).truncatedPairingIntegrand 1 (φ x a) (Φ b) q`;
- there are \(C_c\ge0\) and \(D\in\mathbb N\) with
  \(\lvert wf_{x,a}(z_y,k)\,\overline{wg_b(z_y,k)}\rvert\le C_c(1+\lVert y\rVert)^D\) for all
  \(x\in B_0\), \((a,b)\), `y` and `k`.

The identity holds at every point `q`, with the right side evaluated at the chosen
representative \(\dot q\) = `Quotient.out q`; it makes no claim about the functions `φ x a`,
`Φ b` off \(M(\mathbb A)^1\). The index type of the combined decomposition is `Ia × Ib`, its
coefficients are `wf x a z_y k * star (wg b z_y k)`, and its functions are the pairs
`φ x a`, `Φ b`.

The Library's `weakLeviInductionTests` (module `Langlands.Global.AdelicWeakLeviInductionTests`)
concludes, under the hypotheses of `WeakLeviInductionTestsStatement`, a decomposition of the
normalized slice \(\text{normalizedRelativeLeviSlice}\ 0\ k\ \psi\ (\mathrm{pt}(z)\,m)\) of a
weak constant term \(\psi\) as a double sum \(\sum_a\sum_b w_{a,b}(z,k)\,\mathrm{test}_{a,b}(m)\)
with coefficients bounded by \(C(1+\lVert\log z\rVert)^D\) for the same logarithmic coordinates;
re-indexed over the finite sigma type of pairs \((a,b)\), it has the form of the second slice
decomposition and coefficient bound above.

## Proof

- `star_halfModulus`: the half-modulus is the complex number of a real square root, so it is its
  own conjugate.
- `normalizedRelativeLeviSlice_of_mem_normOne`: the half-modulus is multiplicative, and its value
  at the image of a norm-one Levi point is `1`; so on \(M(\mathbb A)^1\) the normalization only
  involves the split point.
- `normalizedCharacteristicShellLeviFunction_mk`: unfolding the shell coordinates, the value at
  the class of a norm-one point `m` is \(\delta_P^{1/2}(b)^{-2}\,u(P(F)\,a_y m k)\,
  \overline{v(P(F)\,a_y m k)}\) with \(b=e^{-1}y\). The descent hypotheses replace `u`, `v` by
  `f`, `g` at \(a_y m k\), and since the half-modulus is real the factor splits as the product of
  the two normalized slices, the second conjugated. `normalizedCharacteristicShellLeviFunction_eq_slice`
  applies this at the representative `Quotient.out q` of an arbitrary `q`.
- `normalizedCharacteristicShellLeviFunction_eq_sum`: `normalizedRelativeLeviSlice_eq_slice_zero`
  moves the split point into the Levi argument, \(\mathrm{pt}(z_y)\,\dot q\); the slice
  decompositions expand both factors; the central translate by `1` is the identity; and the
  product of the two finite sums is the sum over pairs.
- `exists_norm_log_relativeSplit_le`: the map \(y\mapsto\log z_y\) is an additive continuous map
  from `X` to `ULift (Fin r) → ℝ` (the chart `e` and `logA` are continuous group isomorphisms),
  hence a continuous real-linear map (`AddMonoidHom.toRealLinearMap`); its operator norm `A`
  gives \(\lVert\log z_y\rVert\le A\lVert y\rVert\).
- `exists_shellCoefficient_bound`: from the two coefficient bounds and
  \(1+\lVert\log z_y\rVert\le(1+A)(1+\lVert y\rVert)\),
  \[
  \lvert wf_{x,a}(z_y,k)\rvert\,\lvert wg_b(z_y,k)\rvert
  \le C_f\max(C_g,0)\,(1+A)^{D_f+D_g}\,(1+\lVert y\rVert)^{D_f+D_g}.
  \]
- `shellLeviSliceDecomposition` combines the last two results.

## Source

Patrick Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107, [doi:10.1016/j.aim.2023.109107](https://doi.org/10.1016/j.aim.2023.109107): Lemma 7.2
(journal p. 26), the computation following (7.23) and the use of \(K\)-finiteness with the
induction hypothesis (journal pp. 28–29). The finite-decomposition form of \(K\)-finiteness, the
split-point identity and the polynomial coefficient bounds are the derived content of this module;
Delorme states the step in one sentence.
