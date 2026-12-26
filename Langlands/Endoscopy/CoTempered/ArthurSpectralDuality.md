# Spectral duality and unit root numbers of the two grades of a maximal reflection

`ReflectionAdjoint.ArthurSpectralDualityStatement` is the local-parameter
input for Arthur (2013), (2.3.3) and (2.3.6), pp. 80–81 and 87–88, and for AGIKMS,
arXiv:2410.13504v3, §1.7, in the nonarchimedean maximal reflection. It uses
the notation of `Langlands.Endoscopy.CoTempered.ArthurAdjoint`: an
`ArthurBlock` $B$ for the ordered pair $(P,Q)$, its mixed grade `B.mixed`
and pure grade `B.pureGrade`, the block $C$ of $(Q,P)$, a self-dual measure
$\mu$ for $\psi_F$ and the inversion fields $I$ of the forward lift.

## Antilinear equivalences and reflected grades

For Weil–Deligne pairs $A,B$ over the same extension, an
`AntilinearPairEquiv A B` is a bijection $f\colon V_A\to V_B$ with
$f(v+w)=f(v)+f(w)$ and $f(cv)=\bar c f(v)$ which satisfies
$$
 f(\rho_A(w)v)=\rho_B(w)f(v),\qquad f(N_Av)=N_Bf(v)
$$
for every element $w$ of the Weil group and every $v$. Equivalently $B$ is
isomorphic to the complex conjugate $\bar A$ of $A$: the same group action
and monodromy on $V_A$ with conjugated scalar multiplication.

For grades $a,b$ (`BaseGrade`, graded pairs over the base field),
`GradeReflection a b` asks for two Weil–Deligne isomorphisms:

* `dual`: $b\cong a^\vee$, the contragredient pair of the Library
  (`WeilDeligneRepresentation.dual`), with monodromy $-N^{\mathsf T}$;
* `conjugate`: $b\cong\bar a$, given as an `AntilinearPairEquiv`.

`ReflectionGrades B C` asks for `GradeReflection B.mixed C.mixed` and
`GradeReflection B.pureGrade C.pureGrade`.

### Origin of the two comparisons

At a fixed Levi parameter and spectral argument zero, the invariant Killing
form pairs the Lie algebras of the two opposite unipotent radicals perfectly,
matching each root space with the opposite root space. Thus the grades of
weights $1,2$ pair with those of weights $-1,-2$, respectively. This gives
$b\cong a^\vee$ for the two orderings. A separate argument on Arthur's
p. 88 uses conjugacy of $\phi_{-\mu}$ and $\phi_\mu$ in the dual Levi.
Here $\mu$ denotes the Arthur shift. The Weyl element of the Arthur
$\mathrm{SL}_2$ reverses its diagonal and hence the shifts.

For the conjugate comparison, decompose each Arthur-type grade before
specialization into constituents
$U\otimes D_d\otimes A_m$, where $U$ has bounded Weil image and
$D_d=\operatorname{Sym}^{d-1}\mathbf C^2$ and
$A_m=\operatorname{Sym}^{m-1}\mathbf C^2$ are representations of the
Deligne and Arthur copies of $\mathrm{SL}_2$, respectively. Specializing only
the Arthur factor gives the associated $L$-parameter. Its restriction to
$W\times\{1\}$ on this constituent is
$$
 w\longmapsto\bigoplus_{k=m-1,m-3,\ldots,1-m}
       |w|^{k/2} U(w)\otimes \mathrm{id}_{D_d}
$$
(AGIKMS §§1.1, 1.5). An invariant Hermitian form on $U$, obtained by
averaging over its compact image closure, identifies $\bar U$ with $U^\vee$.
The shifts are real, and matching $k$ with $-k$ changes each shift into
its reciprocal.

Passing to the Weil–Deligne pair introduces the Deligne diagonal. In
`geometricPair` the Weil action on the $k$-summand includes
$D_d(\operatorname{diag}(\nu(w)^{1/2},\nu(w)^{-1/2}))$ for the geometric
norm $\nu$, and monodromy is the differential of the upper unipotent
subgroup on $D_d$ (Tate (4.1.2), AGIKMS §1.7 and Appendix A.1).
Even for $m=1$, the case $d=3$ and $U$ trivial gives geometric Frobenius
eigenvalues $q^{-1},1,q$. The symmetric power has a real model and a
nondegenerate invariant bilinear form $P$ induced by the determinant form
on the standard representation. Conjugation in this model commutes with
the real diagonal and the upper nilpotent $N$. Invariance of $P$ gives
$P(Nx,y)=-P(x,Ny)$ by differentiation. Thus $x\mapsto P(\bar x,-)$
intertwines the diagonal with its contragredient and $N$ with
$-N^{\mathsf T}$.

Together the comparisons give $\bar a\cong a^\vee$ and hence
$\bar a\cong b$. They persist under the dualization in `artinFactorPair`
and the finite-index induction in `B.mixed`. Indeed, conjugate the induced
functions pointwise and sum the dual pairings over coset representatives.
On each coset the same real norm factor multiplies both monodromies.
The Lean statement assumes `ReflectionGrades B C` for the resulting pairs.
It does not derive these identifications from a Levi parameter.

## The conjugation law for Deligne's constants

`EpsilonConjugationStatement` states: for every system of local constants
of the Library (`IsSystem`), every extension $E$, additive character
$\psi$ and Haar measure $\mu$ of $E$, and every antilinear bijection
$f\colon A\to B$ of continuous representations of the Weil group of $E$
that intertwines the actions,
$$
 \overline{\varepsilon(A\otimes\omega_s,\psi,\mu)}
  =\varepsilon(B\otimes\omega_{\bar s},\psi^{-1},\mu)
 \qquad(s\in\mathbb C),
$$
with the values of `conditionalDeligneValue`, where $\psi^{-1}$ is
`oppositeCharacter`. This is Tate, *Number theoretic background*
(Corvallis, 1979), (3.6.10)–(3.6.11): for nonarchimedean $F$ the constant
$\varepsilon_1(V,\psi)$, taken with the measure giving the integers volume
one, satisfies $\varepsilon_1(V^\sigma,\psi^\sigma)=\varepsilon_1(V,\psi)^\sigma$
for every automorphism $\sigma$ of $\mathbb C$. For $\sigma$ complex
conjugation, $\psi^\sigma=\psi^{-1}$ and
$\overline{A\otimes\omega_s}\cong\bar A\otimes\omega_{\bar s}$. A general Haar
measure differs from that one by a positive real factor $r$, which
multiplies $\varepsilon$ by $r^{\dim V}$ (Tate (3.4.3)).

## The statement

`ArthurSpectralDualityStatement` says: for every prime $p$, $p$-adic field
$F$, additive character $\psi$ of $F$, self-dual measure $\mu$, blocks $B,C$
and inversion fields $I$, if `ReflectionGrades B C` holds then

1. `B.Opposite μ C`: for each of the two corresponding pairs of grades the
   matrices of geometric Frobenius on the inertia-fixed monodromy kernels
   are entrywise complex conjugate in suitable bases, and the full epsilon
   factors of the two grades, including the monodromy correction, satisfy
   $\epsilon(1/2+z)=\epsilon(1/2)\exp(cz)$ with one real $c$ common to the
   pair;
2. if moreover `EpsilonConjugationStatement` holds, then
   $|\texttt{B.left}\ \mu\ I\ 0|=1$, that is,
   $|\lambda(w)^{-1}\epsilon_{a_1}(1/2)\epsilon_{a_2}(1/2)|=1$ for the full
   Weyl constant `weylLambda` and the epsilon factors of the two grades.

The first conclusion has no conditional input. The second has exactly one,
`EpsilonConjugationStatement`. Neither conclusion is assumed. The
hypotheses do not include the scalar adjoint identity or the modulus of
the Frobenius eigenvalues after the Arthur shifts. The Weyl integral, its
continuation and the normalized adjoint theorem are not part of this
statement.
