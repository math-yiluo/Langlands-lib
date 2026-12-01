# Slice identities for the weak constant terms of a test form on a shell

In the proof of Lemma 7.2 (journal p. 26), Delorme writes the shell integral of a proper standard
parabolic \(Q\) as an integral over the relative split shell and \(K\) of Levi pairings of the
functions \([E(\lambda)^w_Q]_{M_Q,k}\) and \([\Phi^w_Q]_{M_Q,k}\), where
\([\varphi]_{M_Q,k}(m)=e^{-\rho_Q(H_Q(m))}\varphi(mk)\) (journal pp. 28–29). He then applies the
induction hypothesis, Theorem 7.1 for \(M_Q\), "using \(K\)-finiteness", and passes to the
pairings along the parabolics \(P_1\subset Q\) "using Lemma 3.8 (iv)" (journal p. 29). Lemma
3.8 (iv) (journal p. 14) says that for \(P_1\subset Q\), \(R_1=P_1\cap M_Q\) and \(k\in K\),
\[
(\varphi^w_{P_1})_{M_{P_1},k}=\bigl[\bigl((\varphi^w_Q)_{M_Q,k}\bigr)^w_{R_1}\bigr]_{M_{P_1},1},
\]
with the normalized restriction (3.5) on both sides.

This module carries out the test side of that passage. For a logarithmically square-integrable
automorphic form \(\Phi\) and a weak constant term \(\psi=\Phi^w_{P_J}\) along a standard parabolic
\(P_J\) (Definition 3.7, journal p. 13), it gives finitely many logarithmically square-integrable
automorphic forms \(\Phi_l\) on the Levi \(M_J(\mathbb A)\) and coefficients \(\beta_l\),
continuous and of polynomial growth in the coroot coordinates of the split point, such that

- the normalized Levi slices of \(\psi\) are \(\sum_l\beta_l\,\Phi_l\) at norm-one Levi points;
- for every standard \(P_I\subset P_J\) and every weak constant term \(\chi=\Phi^w_{P_I}\), the
  normalized Levi slices of \(\chi\) are, at norm-one Levi points, the combinations with the same
  coefficients of weak constant terms of the \(\Phi_l\) along \(R_1=P_I\cap M_J\);
- every function on \(P_J(F)\backslash G(\mathbb A)^1\) descending from \(\psi\) has, on the
  shell of \(J\), the form of the statement `WeakShellTestFactorsStatement` of the module
  `Langlands.Global.AdelicWeakShellTestFactors`, with these \(\beta_l\) and \(\Phi_l\).

Compared with `WeakShellTestFactorsStatement`, the coefficients are continuous rather than only
measurable, and the two slice identities are stated explicitly. The forms, the coefficients and
both identities come from the Library theorem `weakLeviInductionTerms` (module
`Langlands.Global.AdelicWeakLeviInductionTerms`). Its two hypotheses are supplied by Library
theorems: the finite automorphic exponent decomposition
`AdelicAutomorphicExponentDecompositionStatement` ((3.2), journal p. 10) by
`adelicNormalizedExponentDecompositionReduction` applied to `parabolicHarishChandraFiniteness`,
and the weighted temperedness `WeakConstantTermLeviTemperedStatement` (Proposition 3.5, journal
p. 12, and Lemma 3.8 (ii), journal p. 14) by `weakConstantTermLeviTempered`. The module proves
no analytic fact beyond those theorems. Both slice identities are asserted at norm-one Levi
points only; the module does not assert that a function descending from \(\psi\) exists.

The module states and proves `WeakShellTestSliceStatement` (proved by `weakShellTestSlice`).

## Data and notation

`F` is a number field and `G` an affine group scheme over `Spec F` whose structure morphism is
affine and locally of finite type (instances `IsAffineHom G.X.hom`, `IsAffine G.X.left`,
`LocallyOfFiniteType G.X.hom`). `fam` is a standard parabolic family of `G`: its fields give the
connected reductivity of `G`, the maximal split torus, the relative roots and coroots, and the
standard parabolics \(P_I\) with unipotent radicals \(U_I\), Levi factors \(M_I\) (`fam.M I`,
included by `fam.l I`) and split components \(A_I\) (`fam.A I`, included by `fam.a I`), indexed
by the standard indices. `J` is a standard index; write \(M=M_J\), \(P=P_J\) and \(j\) for the
inclusion \(M\to P\to G\).

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K`: `K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\) for the minimal standard parabolic \(P_0\).
  \(K_M\) = `K.comap (map F M G j)` is its preimage in \(M(\mathbb A)\); \(K_\infty\) =
  `K.comap (ofInfinite F G)` is its preimage in the infinite adelic points \(G(F_\infty)\), and
  \(K_{M,\infty}\) the preimage of \(K_M\) in \(M(F_\infty)\).
- `rho : MatrixRepresentation G (Fin N)` is a matrix representation, `hsmooth` a smooth
  structure of relative dimension `d` on `G` and `hcalc` an adelic differential commutator for
  it. On \(M\) the module uses the restricted representation `rhoM = rho.restrict j`, the smooth
  structure `hsM = fam.leviSmooth J` and the commutator
  `hcM = adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)`.
- `low = fam.intrinsicStandardFamily J` is the standard parabolic family of \(M\). For `I ≤ J`
  (`hI`), `fam.intrinsicStandardIndex J I hI` is the standard index of `low` with the same simple
  roots as `I`; its standard parabolic is \(R_1=P_I\cap M\).
- `Y` is the quotient \(P(F)\backslash G(\mathbb A)^1\) by the subgroup
  `parabolicRationalNormOneSubgroup (fam.p J)` (the image of the norm-one rational points of
  \(P\)), and `LeftCosetSpace.mk` is the quotient map from \(G(\mathbb A)^1\).
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ` with the sup norm, and
  `e = fam.relativeSplitCoordinatesEquiv J` the coroot-coordinate chart of the relative positive
  split component `relativePositiveSubgroup j (fam.a J)` (positive points of \(A_J\) whose images
  lie in \(G(\mathbb A)^1\)).
- `fam.characteristicShellCoordinates J hK ((r, (b, m)), k)` is the class in `Y` of
  \(r\,a_b\,j(m)\,k\), for \(r\) in the image of \(U(\mathbb A)\) in \(G(\mathbb A)\), \(b\) a
  relative positive split point with image \(a_b\) in \(G(\mathbb A)\), \(m\in M(\mathbb A)^1\)
  and \(k\in K\).
- \(\delta_P^{1/2}(x)\) = `fam.halfModulus J x` is the square root of the normalized idele norm of
  the adjoint determinant of \(x\in P(\mathbb A)\) on \(\mathrm{Lie}\,P\); `hm y` is its value at
  the split point `fam.relativeParabolicSplitPoint J ((e).symm y)`.
- For `f : G(𝔸) → ℂ`, `y : X` and \(k\in K\), `fam.normalizedRelativeLeviSlice y k f` (module
  `Langlands.Global.AdelicNestedNormalizedPairing`) is the function
  \(m\mapsto\delta_P^{1/2}(a_y m)^{-1}f(a_y\,j(m)\,k)\) on \(M(\mathbb A)\), where \(a_y\) is the
  relative split point with coordinates `y`: Delorme's \([f]_{M_Q,k}\) for \(Q=P\), evaluated at
  \(a_y m\).
- `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ`: \(\Phi\) is an automorphic
  form on \(G(F)\backslash G(\mathbb A)\) for \(K_\infty\) and `rho`, transforms under a unitary
  character of the split component \(A_G\), and \(\Phi\,\sigma_{[G]}^{-m}\) is square integrable
  for some `m` (the remark before Delorme's Lemma 7.10, journal p. 33).
- `fam.IsWeakConstantTerm hsmooth Kinf rho I Φ χ`: \(\chi\) is the sum of the terms with unitary
  exponents in an automorphic exponent decomposition (3.2) of the constant term of \(\Phi\) along
  \(P_I\) (Definition 3.7). `(low).IsWeakConstantTerm hsM KMinf rhoM L f w` is the same notion
  for \(M\), the family `low`, \(K_{M,\infty}\), `rhoM`, `hsM` and the index `L` of `low`.

## The statement

`WeakShellTestSliceStatement fam J hK rho hsmooth hcalc` says: assume

1. `0 < N` and `IsClosedSubgroup rho` (a closed matrix embedding of positive size);
2. `IsMaximalCompactSubgroup F G K` (`K` is compact and maximal among compact subgroups of
   \(G(\mathbb A)\)) and `IsMaximalCompactSubgroup F M KM`;
3. `IsIwasawaCompact ((low).p (low).bot) KM`: \(K_M\) is compact and covers \(M(\mathbb A)\)
   with the minimal parabolic of `low`;
4. `Φ ψ : G(𝔸) → ℂ` with `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ` and
   `fam.IsWeakConstantTerm hsmooth Kinf rho J Φ ψ`.

Then there are \(t\in\mathbb N\), coefficients `β : Fin t → X → K → ℂ` and functions
`Φl : Fin t → M(𝔸) → ℂ` such that

- each `Φl l` satisfies `IsLogSquareIntegrableAutomorphicForm F M KM rhoM hsM hcM`;
- each map \((y,k)\mapsto\beta_l(y,k)\) is continuous on `X × K`;
- there are \(C_\beta\ge0\) and \(s\in\mathbb N\) with
  \(\lvert\beta_l(y,k)\rvert\le C_\beta(1+\lVert y\rVert)^s\) for all `l`, `y`, `k`;
- for all `y : X`, \(k\in K\) and \(m\in M(\mathbb A)^1\),
  \[
  \text{normalizedRelativeLeviSlice}\ y\ k\ \psi\ (m)=\sum_{l<t}\beta_l(y,k)\,\Phi_l(m);
  \]
- for every standard index `I ≤ J` (`hI`) and every `χ : G(𝔸) → ℂ` with
  `fam.IsWeakConstantTerm hsmooth Kinf rho I Φ χ`, there are `weak : Fin t → M(𝔸) → ℂ` with
  `(low).IsWeakConstantTerm hsM KMinf rhoM (fam.intrinsicStandardIndex J I hI) (Φl l) (weak l)`
  for every `l`, and, for all `y : X`, \(k\in K\) and \(m\in M(\mathbb A)^1\),
  \[
  \text{normalizedRelativeLeviSlice}\ y\ k\ \chi\ (m)=\sum_{l<t}\beta_l(y,k)\,\mathrm{weak}_l(m);
  \]
- for every `v₀ : Y → ℂ` with \(v_0(P(F)h)=\psi(h)\) for all \(h\in G(\mathbb A)^1\): \(v_0\) at
  the shell coordinates \(((r,(b,m)),k)\) equals \(v_0\) at \(((1,(b,m)),k)\) for all `r`, `b`,
  `m`, `k`, and for all `y : X`, \(k\in K\) and \(m\in M(\mathbb A)^1\),
  \[
  v_0\bigl(((1,(e^{-1}y,m)),k)\bigr)=\delta_P^{1/2}(a_{e^{-1}y})\sum_{l<t}\beta_l(y,k)\,
  \Phi_l(m).
  \]

The forms \(\Phi_l\) and the coefficients \(\beta_l\) depend on \(\Phi\), \(\psi\) and the data
above; they do not depend on `I`, `χ` or `v₀`. The functions `weak` depend on `I` and `χ`.

In the application, \(\chi\) is \(\Phi^w_{P_I}\), and the second identity is the test side of
Lemma 3.8 (iv) combined with the finite decomposition of \([\Phi^w_Q]_{M_Q,k}\): the normalized
slice of \(\Phi^w_{P_I}\) is the combination, with the coefficients of the decomposition, of the
weak constant terms along \(R_1\) of the forms \(\Phi_l\).

## Proof

The split component \(A_J\) is a split torus, isomorphic to \(\mathbb G_m^{I_0}\) for a finite
type \(I_0\) (`(fam.isCompatible J).splitComponent`); reindexing by `Fin (card I₀)` through
`LocalSplitCell.exponentEquivGroupIso` gives a splitting `eA` with `ULift (Fin r)` coordinates.

`weakLeviInductionTerms` (with `eA`, the exponent decomposition
`adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness` and
`weakConstantTermLeviTempered`, and hypotheses 1–4 and `hK`) gives finitely many forms
\(\mathrm{test}_{a,b}\) (\(a<s\), \(b<n_a\)) that are logarithmically square integrable on \(M\),
coefficients \(w_{a,b}(z,k)\) jointly continuous in the positive split point \(z\) and
\(k\in K\), with \(\lvert w_{a,b}(z,k)\rvert\le C(1+\lVert\log z\rVert)^D\), such that

- \(\text{normalizedRelativeLeviSlice}\ y\ k\ \psi\ (m)=\sum_a\sum_b
  w_{a,b}(z_y,k)\,\mathrm{test}_{a,b}(m)\) for norm-one `m`, where \(z_y\) is the positive split
  point with coordinates `y`;
- for every `I ≤ J` and every weak constant term \(\chi\) of \(\Phi\) along \(P_I\), there are
  weak constant terms \(\mathrm{weak}_{a,b}\) of the \(\mathrm{test}_{a,b}\) along the intrinsic
  index of `I` with \(\text{normalizedRelativeLeviSlice}\ y\ k\ \chi\ (m)=\sum_a\sum_b
  w_{a,b}(z_y,k)\,\mathrm{weak}_{a,b}(m)\) for norm-one `m`. (The Library proves this identity
  with nested weak transitivity, the intrinsic form of Lemma 3.8 (iv) and
  `normOneWeakLinearCombination`.)

The pairs \((a,b)\) form a finite sigma type, enumerated by `Fin t` through `Fintype.equivFin`;
set \(\beta_l(y,k)=w_{a,b}(z_y,k)\), \(\Phi_l=\mathrm{test}_{a,b}\) and
\(\mathrm{weak}_l=\mathrm{weak}_{a,b}\) for the pair \((a,b)\) of `l`. A lemma `hsum` rewrites the
double sums over \((a,b)\) as sums over `Fin t` (`Fintype.sum_sigma`, `Equiv.sum_comp`); this
gives both slice identities.

- Continuity: \((y,k)\mapsto(z_y,k)\) is continuous (the chart `e` is a homeomorphism), so
  \(\beta_l\) is continuous.
- Bound: `exists_norm_log_relativeSplit_le` (module
  `Langlands.Global.AdelicCharacteristicShellLeviSlice`) gives \(A\ge0\) with
  \(\lVert\log z_y\rVert\le A\lVert y\rVert\), hence
  \(1+\lVert\log z_y\rVert\le(1+A)(1+\lVert y\rVert)\) and
  \(\lvert\beta_l(y,k)\rvert\le C(1+A)^D(1+\lVert y\rVert)^D\).
- Radical invariance: `characteristicShellCoordinates_radical_invariant` (module
  `Langlands.Global.AdelicWeakShellTestFactors`), with the left invariance of \(\psi\) under the
  image of \(U(\mathbb A)\) from `IsWeakConstantTerm.isAutomorphicOn`.
- Shell form: `characteristicShellCoordinates_eq_halfModulus_mul_slice` (same module) writes
  \(v_0\) at \(((1,(e^{-1}y,m)),k)\) as \(\delta_P^{1/2}(a_{e^{-1}y})\) times the slice at \(0\)
  evaluated at the point of \(z_y m\); `normalizedRelativeLeviSlice_eq_slice_zero` turns this into
  the slice at `y` evaluated at `m`, and the first slice identity concludes.

## Source

Patrick Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107, [doi:10.1016/j.aim.2023.109107](https://doi.org/10.1016/j.aim.2023.109107): (3.2)
(journal p. 10); Proposition 3.5 (journal p. 12); Definition 3.7 (journal p. 13); (3.5) and
Lemma 3.8 (ii), (iv) (journal p. 14); Lemma 7.2 (journal p. 26); the functions
\([\varphi]_{M_Q,k}\) after (7.23), the use of \(K\)-finiteness with the induction hypothesis and
of Lemma 3.8 (iv) (journal pp. 28–29); the remark before Lemma 7.10 (journal p. 33). Delorme
states the finite decomposition and the passage to the parabolics \(P_1\subset Q\) in two
sentences; the shell-coordinate form, the explicit coefficient bounds in the coroot coordinates
and the common coefficients of the two slice identities are the derived content of the Library
theorem `weakLeviInductionTerms` and of this module.
