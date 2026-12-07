# Automorphic forms on `GG` as functions on the adelic points of the group scheme

Lean module: `Langlands.Shimura.PEL.HarrisAutomorphicGroupSchemeTransport`.

Let `D` be central simple unitary data with Harris signature charts `C` (general `Φ`). An
automorphic form \(\varphi\) in `D.automorphicForms C` is a function on
`D.AdelicPoints` \(= GG(\mathbb R)\times GG(\mathbb A_f)\). Composing with the continuous group
isomorphism `D.adelicPointsContinuousEquiv` from the adelic points of the similitude group scheme
`D.rationalGroupScheme` gives a function \(f(g)=\varphi(\Psi g)\) on those adelic points. This
module proves the properties of \(f\) that appear as hypotheses of Harish-Chandra's finiteness
theorem for group schemes, `RationalHarishChandraFinitenessStatement`
(module `Langlands.Automorphic.GroupSchemeArchimedeanHarishChandraFiniteness`), other than
moderate growth (for which see `Langlands.Shimura.PEL.HarrisAutomorphicCharacterGrowth`).

## Transport of the defining conditions

- `continuous_automorphicForm`: an automorphic form is continuous on
  \(GG(\mathbb R)\times GG(\mathbb A_f)\). It is smooth, hence continuous, in the real variable
  (`KottwitzReal.continuous_of_isSmoothReal`), and right invariant under a compact open subgroup
  of \(GG(\mathbb A_f)\), hence locally constant in the finite variable.
- `isLeftInvariantUnder_automorphicForm`: \(f\) is left invariant under the rational points of
  the group scheme, because \(\Psi\) carries them to the diagonal rational points
  (`adelicPointsContinuousEquiv_rational`).
- `functionInfiniteSlice_automorphicForm`: the infinite slice of \(f\) at a finite point \(b\)
  is \(a\mapsto\varphi(\Theta a,\Xi b)\), where `D.infiniteAdelicPointsContinuousEquiv` \((\Theta)\)
  and `D.finiteAdelicPointsContinuousEquiv` \((\Xi)\) are the components of \(\Psi\).
- `automorphicForm_mul_ofFinite`: if \(\varphi\) is fixed by right translation by a compact open
  subgroup \(J\) of \(GG(\mathbb A_f)\), then \(f(g\,b)=f(g)\) for every finite point \(b\) with
  \(\Xi b\in J\).

## Infinitesimal character

- `envelopingCenterCharacter`: if a nonzero automorphic form is an eigenvector of every \(z\) in
  the centre of \(U(\mathfrak g_{\mathbb C})\), with eigenvalue \(c(z)\), then \(c\) is a
  \(\mathbb C\)-algebra homomorphism; its value is \(c\) (`envelopingCenterCharacter_apply`).
- `finite_quotient_ker_algHom`: the kernel of a character of a commutative \(\mathbb C\)-algebra
  has a finite-dimensional quotient (of dimension at most one, by the first isomorphism theorem).
- `plotSmoothCenterAction_automorphicForm`: if the centre acts on \(\varphi\) through a character
  \(\chi\), then every element of the kernel of \(\chi\), transported to the centre of the adelic
  enveloping algebra by `D.centerEquiv C hsmooth`, annihilates every infinite slice of \(f\). The
  proof identifies the slice with `D.adelicSlice` and uses the compatibility
  `adelicSlice_centerAction` of the two centre actions.

## \(K_\infty\)-types

Let \(\tau\) be a homomorphism from \(K_\infty=\)`D.archimedeanCentralizer C` to
\(M_d(\mathbb C)\).

- `extendedMatrixRepresentation` extends \(\tau\) by zero to \(GG(\mathbb R)\).
- For a subgroup \(H\) of the archimedean adelic points and \(a\in GG(\mathbb R)\),
  `matrixCoefficientMap τ H a` sends a pair \((\ell_1,\ell_2)\) of linear forms on
  \(M_d(\mathbb C)\) to the function on \(H\) equal to \(\ell_1(\tau(\Theta k))\) when
  \(\Theta k\in K_\infty\) and to \(\ell_2(\tau(a^{-1}\Theta k))\) otherwise;
  `matrixCoefficientSpace τ H a` is its range, finite-dimensional
  (`finiteDimensional_matrixCoefficientSpace`).
- `mem_matrixCoefficientSpace`: suppose every \(k\in H\) with \(\Theta k\notin K_\infty\) has
  \(a^{-1}\Theta k\in K_\infty\). If \(T\) is a \(K_\infty\)-intertwiner from \(\tau\) to the
  automorphic forms (`PlaceComponent.intertwiners`), then for every \(x\) and every adelic point
  \(g\) the function \(k\mapsto (Tx)(\Psi(g\,k))\) on \(H\) lies in `matrixCoefficientSpace τ H a`:
  it is \(\ell_1(\tau(\Theta k))\) with \(\ell_1(M)=(T(Mx))(\Psi g)\) on the part of \(H\) in
  \(K_\infty\), and \(\ell_2(\tau(a^{-1}\Theta k))\) with
  \(\ell_2(M)=(T(Mx))(p_1a,p_2)\), \(p=\Psi g\), on its complement.
- `multiplier_eq_one_or_neg_one_of_isCompact`: an element of a compact subgroup of
  \(GG(\mathbb R)\) has multiplier \(\pm1\), since the absolute values of the multipliers of its
  powers stay in a compact subset of the positive reals.
- `exists_isMaximalCompact_archimedeanCentralizer_coset`: there are a maximal compact subgroup
  \(H\) of the archimedean adelic points of the group scheme and \(a\in GG(\mathbb R)\) such that
  every \(k\in H\) with \(\Theta k\notin K_\infty\) satisfies \(a^{-1}\Theta k\in K_\infty\). The
  proof transports the maximal compact subgroup \(K\) of `KottwitzReal.harrisFullGroupMaximalCompact`,
  whose multiplier-one part and whose intersection with \(K_\infty\) coincide. Elements of \(K\)
  outside \(K_\infty\) therefore have multiplier \(-1\); if there is one, \(b\), then \(a=b\)
  works, and otherwise \(a=1\) does.
