# Factor decompositions of a weak constant term on a proper shell

In the proof of Lemma 7.2 (journal p. 26), Delorme writes the shell integral of a proper standard
parabolic \(Q\) as an integral over the relative split shell and \(K\) of Levi pairings of the
functions \([E(\lambda)^w_Q]_{M_Q,k}\) and \([\Phi^w_Q]_{M_Q,k}\), where
\([\varphi]_{M_Q,k}(m)=e^{-\rho(H_Q(m))}\varphi(mk)\) (journal pp. 28–29). He then applies the
induction hypothesis, Theorem 7.1 for \(M_Q\), "using \(K\)-finiteness" (journal p. 29). This
module carries out the test side of that step. For a logarithmically square-integrable
automorphic form \(\Phi\) and a weak constant term \(\psi=\Phi^w_{P_J}\) along a standard parabolic
\(P_J\) (Definition 3.7, journal p. 13), every function \(v_0\) on \(P_J(F)\backslash G(\mathbb
A)^1\) that descends from \(\psi\) is written, on the shell of \(J\), as the half-modulus of
\(P_J\) at the split point times a finite combination of fixed logarithmically square-integrable
automorphic forms \(\Phi_l\) on the Levi \(M_J(\mathbb A)\), with measurable coefficients of
polynomial growth in the coroot coordinates of the split point. The forms and coefficients are
those of the Library's `weakLeviInductionTests`, whose weighted input
`WeakConstantTermLeviTemperedStatement` is the Library theorem `weakConstantTermLeviTempered`
(Delorme, Proposition 3.5, journal p. 12, and Lemma 3.8 (ii), journal p. 14). The module also records that \(v_0\)
is invariant under the unipotent radical in the shell coordinates.

The module states and proves `WeakShellTestFactorsStatement` (proved by `weakShellTestFactors`),
and proves the lemmas `characteristicShellCoordinates_radical_invariant`,
`characteristicShellCoordinates_eq_halfModulus_mul_slice` and `isClosedSubgroup_leviRestrict`.
It proves no analytic fact beyond those supplied by `weakLeviInductionTests` and
`weakConstantTermLeviTempered`; it does not assert that a function \(v_0\) descending from
\(\psi\) exists.

## Data and notation

`F` is a number field and `G` an affine group scheme over `Spec F` whose structure morphism is
affine and locally of finite type (instances `IsAffineHom G.X.hom`, `IsAffine G.X.left`,
`LocallyOfFiniteType G.X.hom`). `fam` is a standard parabolic family of `G`: its fields give the
connected reductivity of `G`, the maximal split torus, the relative roots and coroots, and the
standard parabolics \(P_I\) with unipotent radicals \(U_I\) (`fam.U I`, included by
`fam.iU I`), Levi factors \(M_I\) (`fam.M I`, included by `fam.l I`) and split components \(A_I\)
(`fam.A I`, included by `fam.a I`), indexed by the standard indices. `J` is a standard index;
write \(M=M_J\), \(P=P_J\) and \(j\) for the inclusion \(M\to P\to G\).

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K`: `K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\) for the minimal standard parabolic \(P_0\).
  \(K_M\) = `K.comap (map F M G j)` is its preimage in \(M(\mathbb A)\), and \(K_\infty\) =
  `K.comap (ofInfinite F G)` its preimage in the infinite adelic points \(G(F_\infty)\).
- `rho : MatrixRepresentation G (Fin N)` is a matrix representation, `hsmooth` a smooth
  structure of relative dimension `d` on `G` and `hcalc` an adelic differential commutator for
  it. On \(M\) the module uses the restricted representation `rho.restrict j`, the smooth
  structure `fam.leviSmooth J` and the commutator `adelicDifferentialCommutator_of_smooth F M
  (fam.leviSmooth J)`.
- `Y` is the quotient \(P(F)\backslash G(\mathbb A)^1\) by the subgroup
  `parabolicRationalNormOneSubgroup (fam.p J)` (the image of the norm-one rational points of
  \(P\)), and `LeftCosetSpace.mk` is the quotient map from \(G(\mathbb A)^1\).
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ` with the sup norm, and
  `e = fam.relativeSplitCoordinatesEquiv J` the coroot-coordinate chart of the relative positive
  split component `relativePositiveSubgroup j (fam.a J)` (positive points of \(A_J\) whose images
  lie in \(G(\mathbb A)^1\)). For `y : X`, \(z_y\) = `((e).symm y).val` is the underlying point of
  the positive subgroup `intrinsicSubgroup F (fam.A J)`, and
  `pt = positivePointMap F M (fam.A J) (fam.a J)` maps that subgroup into \(M(\mathbb A)\).
- `fam.characteristicShellCoordinates J hK ((r, (b, m)), k)` is the class in `Y` of
  \(r\,a_b\,j(m)\,k\), for \(r\) in the image of \(U(\mathbb A)\) in \(G(\mathbb A)\) (the adelic
  points of the subgroup functor `SubgroupFunctor.range (fam.iU J ≫ fam.p J)`), \(b\) a relative
  positive split point with image \(a_b\) in \(G(\mathbb A)\), \(m\in M(\mathbb A)^1\) and
  \(k\in K\) (`characteristicShellRepresentative_val`).
- \(\delta_P^{1/2}(x)\) = `fam.halfModulus J x` is the square root of the normalized idele norm of
  the adjoint determinant of \(x\in P(\mathbb A)\) on \(\mathrm{Lie}\,P\), a nonzero real number;
  `hm y` is its value at the split point `fam.relativeParabolicSplitPoint J ((e).symm y)`.
- For `f : G(𝔸) → ℂ`, `fam.normalizedRelativeLeviSlice x k f m` (module
  `Langlands.Global.AdelicNestedNormalizedPairing`) is
  \(\delta_P^{1/2}(a_x m)^{-1}f(a_x\,j(m)\,k)\); at \(x=0\) it is Delorme's
  \([f]_{M_Q,k}(m)\) for \(Q=P\).
- `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ`: \(\Phi\) is an automorphic
  form on \(G(F)\backslash G(\mathbb A)\) for \(K_\infty\) and `rho`, transforms under a unitary
  character of the split component \(A_G\), and \(\Phi\,\sigma_{[G]}^{-m}\) is square integrable
  for some `m` (the remark before Delorme's Lemma 7.10, journal p. 33).
- `fam.IsWeakConstantTerm hsmooth Kinf rho J Φ ψ`: \(\psi\) is the sum of the terms with unitary
  exponents in an automorphic exponent decomposition of the constant term of \(\Phi\) along \(P\)
  (Definition 3.7). Such a \(\psi\) is automorphic on \(U(\mathbb A)M(F)\backslash G(\mathbb A)\)
  (`IsWeakConstantTerm.isAutomorphicOn`), in particular left invariant under the image of
  \(U(\mathbb A)\).

## The statements

`characteristicShellCoordinates_radical_invariant`: if `f : G(𝔸) → ℂ` satisfies
\(f(u\,g)=f(g)\) for every \(u\) in the image of \(U(\mathbb A)\) and every \(g\), and
`v₀ : Y → ℂ` satisfies \(v_0(P(F)h)=f(h)\) for \(h\in G(\mathbb A)^1\), then
\(v_0\) at the shell coordinates \(((r,(b,m)),k)\) equals \(v_0\) at \(((1,(b,m)),k)\), for all
`r`, `b`, `m`, `k`.

`characteristicShellCoordinates_eq_halfModulus_mul_slice`: if \(v_0(P(F)h)=f(h)\) for
\(h\in G(\mathbb A)^1\), then for `y : X`, \(k\in K\) and \(m\in M(\mathbb A)^1\),
\[
v_0\bigl(((1,(e^{-1}y,m)),k)\bigr)=\delta_P^{1/2}(a_{e^{-1}y})\cdot
\text{normalizedRelativeLeviSlice}\ 0\ k\ f\ (\mathrm{pt}(z_y)\,m).
\]

`isClosedSubgroup_leviRestrict`: if `rho` is a closed matrix embedding (`IsClosedSubgroup rho`),
so is its restriction `rho.restrict j` to \(M\).

`WeakShellTestFactorsStatement fam J hK rho hsmooth hcalc` says: assume

1. `0 < N` and `IsClosedSubgroup rho` (a closed matrix embedding of positive size);
2. `IsMaximalCompactSubgroup F G K` (`K` is compact and maximal among compact subgroups of
   \(G(\mathbb A)\)) and `IsMaximalCompactSubgroup F M KM`;
3. `IsIwasawaCompact ((low).p (low).bot) KM`, where `low = fam.intrinsicStandardFamily J` is the
   standard parabolic family of \(M\): \(K_M\) is compact and covers \(M(\mathbb A)\) with the
   minimal parabolic of `low`;
4. `Φ ψ : G(𝔸) → ℂ` with `IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ` and
   `fam.IsWeakConstantTerm hsmooth Kinf rho J Φ ψ`.

Then there are \(t\in\mathbb N\), coefficients `β : Fin t → X → K → ℂ` and functions
`Φl : Fin t → M(𝔸) → ℂ` such that

- each `Φl l` satisfies `IsLogSquareIntegrableAutomorphicForm F M KM (rho.restrict j)
  (fam.leviSmooth J) (adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J))`;
- each map \((y,k)\mapsto\beta_l(y,k)\) is measurable on `X × K`;
- there are \(C_\beta\ge0\) and \(s\in\mathbb N\) with
  \(\lvert\beta_l(y,k)\rvert\le C_\beta(1+\lVert y\rVert)^s\) for all `l`, `y`, `k`;
- for every `v₀ : Y → ℂ` with \(v_0(P(F)h)=\psi(h)\) for all \(h\in G(\mathbb A)^1\): \(v_0\) is
  invariant under the radical in the shell coordinates, as in
  `characteristicShellCoordinates_radical_invariant`, and for all `y : X`, \(k\in K\) and
  \(m\in M(\mathbb A)^1\),
  \[
  v_0\bigl(((1,(e^{-1}y,m)),k)\bigr)=\delta_P^{1/2}(a_{e^{-1}y})\sum_{l<t}\beta_l(y,k)\,
  \Phi_l(m).
  \]

The forms \(\Phi_l\) and coefficients \(\beta_l\) depend on \(\Phi\), \(\psi\) and the data above,
not on `v₀`. The identity is asserted on norm-one Levi points \(m\) only.

## Proof

- `characteristicShellCoordinates_radical_invariant`: by `characteristicShellCoordinates_eq_mk`
  and `characteristicShellRepresentative_val`, the two values are \(f(r\,a_b\,j(m)\,k)\) and
  \(f(a_b\,j(m)\,k)\); `r` is the image of a point of \(U(\mathbb A)\), and the invariance of `f`
  applies.
- `characteristicShellCoordinates_eq_halfModulus_mul_slice`: the left side is
  \(f(a_{e^{-1}y}\,j(m)\,k)\). By `normalizedRelativeLeviSlice_eq_slice_zero` the right-hand slice
  is the slice at `y` evaluated at `m`, and by `normalizedRelativeLeviSlice_of_mem_normOne` (for
  norm-one `m` only the split point enters the normalization) it is
  \(\delta_P^{1/2}(a_{e^{-1}y})^{-1}f(a_{e^{-1}y}\,j(m)\,k)\); the half-modulus does not vanish.
- `isClosedSubgroup_leviRestrict`: the Levi and parabolic inclusions of `fam` are closed
  subgroups, and closed subgroups compose.
- `weakShellTestFactors`: the split component \(A_J\) is a split torus, isomorphic to
  \(\mathbb G_m^I\) for a finite type \(I\); reindexing by `Fin (card I)` (through
  `LocalSplitCell.exponentEquivGroupIso`) gives a splitting `eA` with `ULift (Fin r)` coordinates.
  `weakLeviInductionTests` with `eA` and `weakConstantTermLeviTempered` gives finitely many forms
  \(\mathrm{test}_{a,b}\) (\(a<s\), \(b<n_a\)) that are logarithmically square integrable on
  \(M\), coefficients \(w_{a,b}(z,k)\) continuous on \(Z\times K\) with
  \(\lvert w_{a,b}(z,k)\rvert\le C(1+\lVert\log z\rVert)^D\), and
  \(\text{normalizedRelativeLeviSlice}\ 0\ k\ \psi\ (\mathrm{pt}(z)\,m)=\sum_a\sum_b
  w_{a,b}(z,k)\,\mathrm{test}_{a,b}(m)\) for norm-one `m`. The pairs \((a,b)\) form a finite sigma
  type, enumerated by `Fin t` through `Fintype.equivFin`; set
  \(\beta_l(y,k)=w_{a,b}(z_y,k)\) and \(\Phi_l=\mathrm{test}_{a,b}\) for the pair \((a,b)\) of
  `l`. Measurability: \((y,k)\mapsto(z_y,k)\) is continuous, so \(\beta_l\) is continuous.
  Bound: `exists_norm_log_relativeSplit_le` (module
  `Langlands.Global.AdelicCharacteristicShellLeviSlice`) gives \(A\ge0\) with
  \(\lVert\log z_y\rVert\le A\lVert y\rVert\), hence
  \(1+\lVert\log z_y\rVert\le(1+A)(1+\lVert y\rVert)\) and
  \(\lvert\beta_l(y,k)\rvert\le C(1+A)^D(1+\lVert y\rVert)^D\). Radical invariance: the first
  lemma, with the left invariance of \(\psi\) under \(U(\mathbb A)\subseteq U(\mathbb A)M(F)\)
  from `IsWeakConstantTerm.isAutomorphicOn`. Decomposition: the second lemma, the reconstruction
  at \(z=z_y\), and the reindexing of the double sum over the sigma type and `Fin t`.

## Source

Patrick Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107, [doi:10.1016/j.aim.2023.109107](https://doi.org/10.1016/j.aim.2023.109107): Definition
3.7 (journal p. 13); Proposition 3.5 (journal p. 12) and Lemma 3.8 (ii) (journal p. 14), through
`weakConstantTermLeviTempered`; Lemma 7.2 (journal p. 26); the functions
\([\varphi]_{M_Q,k}\) after (7.23) and the use of \(K\)-finiteness with the induction hypothesis
(journal pp. 28–29); the remark before Lemma 7.10 (journal p. 33). Delorme states the finite decomposition in one sentence; the shell-coordinate
form, the radical invariance and the coefficient bounds in the coroot coordinates are the derived
content of this module.
