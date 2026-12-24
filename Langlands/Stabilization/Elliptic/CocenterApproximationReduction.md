# Cocenter approximation from the adelic factorization of the cocenter

`cocenterApproximation_of_adelicCocenterFactorization` derives
`Langlands.Stabilization.Elliptic.CocenterApproximationStatement` from
`Langlands.Global.AdelicCocenterFactorizationStatement`, the factorization
$C(\mathbb A) = C(F)\cdot q(G(\mathbb A))$ of the adelic points of the cocenter
$q\colon G\to C = G/G_{\mathrm{der}}$. This is the image calculation in the proof of Theorem 6.6
of Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986),
pp. 383–384, from the point where the arithmetic input is used.

## Notation

As in `CocenterApproximationStatement`: $K$ is the algebraic closure of the number field $F$,
$\mathbb A$ the adeles, $B = K\otimes_F\mathbb A$, $\Gamma = \mathrm{Gal}(K/F)$ acting on $B$
through $K$. For a `RegularDatum` $r$, $T$ is the maximal torus `r.a.torus` of $G_0$,
$\iota\colon T_1\to T$ is `r.a.scToTorus`, $d\colon D\to G$ is `r.d`, and
$\psi_B\colon T(B)\to G(B)$ is `RegularDatum.torusImage`.

## The proof

The cocenter $q\colon G\to C$ is taken from `cocenterQuotientExistence`: $C$ is an affine
torus and $q$ is an fppf quotient by the range of $d$.

1. `RegularDatum.conjugate_cocenter_torusImage`: if $t\,\sigma(t)^{-1}\in\iota(T_1(B))$ for every
   $\sigma$, then $q(\psi_B(t))$ is fixed by $\Gamma$. The conjugate $\sigma(\psi_B(t))$ is
   $\psi_B(\sigma t)$ conjugated by a point of $d(D(B))$
   (`RegularDatum.conjugate_torusImage`); points of $\psi_B(\iota(T_1(B)))$ lie in $d(D(B))$
   (`RegularDatum.exists_derived_of_scTorus`); and $q$ kills $d(D)$
   (`RelativeRoot.IsFppfQuotient.comp_comp_eq_one`).
2. Galois descent for the possibly infinite Galois extension $K/F$:
   `TensorGaloisPoint.mem_range_includeRight_iff_of_isGalois` shows that the elements of
   $K\otimes_F A$ fixed by every automorphism of $K/F$ are those of $A$; it expands in a basis
   of the $F$-vector space $A$ and uses `InfiniteGalois.mem_range_algebraMap_iff_fixed`
   coefficientwise. `TensorGaloisPoint.exists_extend_eq_of_isGalois` deduces that a
   Galois-fixed $K\otimes_F A$-point of an affine group comes from an $A$-point. So
   $q(\psi_B(t))$ is the image of some $x_0\in C(\mathbb A)$.
3. `AdelicCocenterFactorizationStatement` writes $x_0 = c\cdot q(k)$ with $c\in C(F)$ and
   $k\in G(\mathbb A)$.
4. `RegularDatum.exists_torus_comp_eq`: over $K$ every point of $C$ is $q(\psi(w))$ for some
   $w\in T(K)$. The point lifts to $G(K)$ because $q$ is surjective and locally of finite
   presentation and $K$ is algebraically closed (`exists_comp_eq_of_surjective`, from
   `LangWeil.SpaceFamily.exists_lift_of_surjective`); the lift, moved to $G_0(K)$ by $\psi^{-1}$,
   is a product of a point of the derived group and a point of $T$
   (`derivedMaximalTorusProductSurjectivity`), and $q$ kills the image of the derived group of
   $G_0$. This gives $w$ with $q(\psi(w)) = c^{-1}$.
5. `RegularDatum.exists_scTorus_coboundary`: since $c^{-1}$ is fixed by $\Gamma$ and $\sigma\psi$
   differs from $\psi$ by an inner automorphism, $\psi(\sigma(w)^{-1}w)$ has trivial image in $C$,
   so it lies in $d(D(K))$ (`RelativeRoot.IsFppfQuotient.fibers_iff`); then
   `RegularDatum.exists_scTorus` gives $\varepsilon_\sigma\in T_1(K)$ with
   $\iota(\varepsilon_\sigma) = w\,\sigma(w)^{-1}$.
6. `RegularDatum.comp_cocenter_eq` and `RegularDatum.exists_derived_mul_extend`: the image of $w$
   in $C(B)$ is that of $c^{-1}$ (`RegularDatum.affinePointsTarget_torusImage_geometricDiagonal`
   and `geometricDiagonal_ofId_eq_extend_rational`), so $\psi_B(wt)\,d(g)$ and $k$ have the same
   image in $C(B)$, and by `RelativeRoot.IsFppfQuotient.fibers_iff` there is $u\in D(B)$ with
   $\psi_B(wt)\,d(g) = d(u)\,k$.

`RegularDatum.exists_cocenterApproximation` assembles these steps, and
`cocenterApproximation_of_adelicCocenterFactorization` restates it in the form of
`CocenterApproximationStatement`.

Kottwitz states step 2 as the Galois invariance of the image of $t$ in $C(\bar{\mathbb A})$; the
Lean proof works with $B = K\otimes_F\mathbb A$, which `CocenterApproximationStatement` uses in
place of $\bar{\mathbb A}$.

This file does not prove `AdelicCocenterFactorizationStatement`. It takes that statement as a
hypothesis.
