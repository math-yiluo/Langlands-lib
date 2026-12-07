# Order-zero Schwartz decay on the Harris norm-one group

Module `Langlands.Shimura.PEL.HarrisNormOneCoefficientDecay`.

## Declarations

Let `D : CentralSimpleUnitaryData E F A n` and
`C : HarrisSignatureCharts D.toSecondKindInvolution n Φ`, with the parameters and
typeclasses of `Langlands.Shimura.PEL.HarrisKottwitzRealTests`. In namespace
`Langlands.Shimura.KottwitzReal`, use universes `u v w h` and write
`σ = D.rationalInvolution`, `G = AlgebraInvolution.Points σ ℝ`, and `G₁ = ↥(normOne σ)`.

```lean
def harrisDistinguishedHeight (γ : G) : ℝ :=
  ∑ i, ∑ j, ‖pointMatrices D C γ C.distinguished i j‖ ^ 2

def HarrisNormOneCoefficientDecayStatement : Prop :=
  ∀ (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, P.IsDiscreteSeries μ →
  ∀ (x y : P.finitePart.toSubmodule) (s : ℝ), ∃ M : ℝ, ∀ g : G₁,
    ‖⟪(x : P.Space), P.action g.val (y : P.Space)⟫_ℂ‖ ≤
      M * harrisDistinguishedHeight D C g.val ^ (-(((n : ℝ) - 1) / 2)) *
        (1 + Real.log (harrisDistinguishedHeight D C g.val)) ^ (-s)
```

The height \(H\) is the square of the Hilbert–Schmidt norm of the matrix at
`C.distinguished`. For each Haar measure \(\mu\) on \(G_1\), the proposition uses
`RealRepresentation.IsDiscreteSeries μ`, which asks for unitarity on \(G_1\)
and \(L^2(G_1,\mu)\) coefficients of pairs of \(K_\infty\)-finite vectors.
The vectors in the estimate are drawn from `RealRepresentation.finitePart`,
the \(K_\infty\)-finite subrepresentation. Both real exponents in the bound
act on positive bases on \(G_1\).

## The distinguished height and the Cartan distance

The real matrix chart identifies \(G\) with the tuples of complex matrices
\((B_\tau)_\tau\) at the real places \(\tau\) of \(E\) with a common real
similitude multiplier \(\nu\). In the chart,
\(B_\tau^* J_\tau B_\tau=\nu J_\tau\), as expressed by
`conjTranspose_pointMatrices_similitude`. The matrix \(J\) at
`C.distinguished` is \(\operatorname{diag}(1,\ldots,1,-1)\), and \(J_\tau\)
is definite at all other places. The rank satisfies \(n\ge 2\).
In \(G_1\), the multiplier satisfies \(\nu^2=1\).

On the multiplier-one subgroup \(G^+=\ker\nu\), the distinguished factor
is \(U(n-1,1)\). Left and right multiplication by
\(U(n-1)\times U(1)\) preserve the Hilbert–Schmidt norm since these matrices
are unitary for the standard positive definite form. In the Cartan
decomposition, take \(a_t\) for \(t\ge 0\) to have the block
\(\begin{pmatrix}\cosh t&\sinh t\\ \sinh t&\cosh t\end{pmatrix}\) on the first
and last coordinates and the identity on the others. Then
\[
H(a_t)=2\cosh(2t)+n-2=e^{2t}+e^{-2t}+n-2,\qquad
e^{2t}\le H(a_t)\le n e^{2t}.
\]
Every point of \(G^+\) has the height of its distinguished Cartan factor.
In particular \(H\ge n\) and \(1+\log H\) is comparable to \(1+t\).
Harish-Chandra defines the distance by \(\sigma(k\exp X)=\|X\|\) using an
invariant Euclidean norm on the noncompact part of the Cartan decomposition.
On \(S=SU(n-1,1)\) this gives \(\sigma(a_t)=ct\), with
\(c=\|\log a_1\|>0\). Dividing the norm by \(c\) gives the normalization
in which \(e^{2\sigma}\le H\le n e^{2\sigma}\). For the original choice of
norm the comparison is with \(e^{2\sigma/c}\), and \(1+\sigma\) remains
comparable to \(1+t\). [Harish-Chandra, §7, printed p. 15][hc-distance]

## The Schwartz weight

Section 9 of Harish-Chandra defines the order-zero seminorms by
\(\sup_g |f(g)|\Xi(g)^{-1}(1+\sigma(g))^r\) for real \(r\). The seminorms
defining \(\mathcal C(S)\) also apply these bounds to the left and right
derivatives. [Harish-Chandra, §9, printed p. 19][hc-schwartz]

On the positive Cartan ray of \(S\), the generator \(\log a_1\) has
eigenvalues \(1,0,-1\) on the standard complex space, with the zero
eigenspace of dimension \(n-2\). The positive eigenvalues of its adjoint
action on \(\mathfrak{sl}_n(\mathbb C)\) are thus \(1\) with multiplicity
\(2(n-2)\) and \(2\) with multiplicity \(1\), omitting \(1\) when \(n=2\).
This gives \(\rho(\log a_t)=(n-1)t\).

Wallach's bounds \(a^{-\rho}\le\Xi(a)\le C_0 a^{-\rho}(1+\log\|a\|)^d\)
on the closed positive chamber give
\[
e^{-(n-1)t}\le\Xi(a_t)\le C_1 e^{-(n-1)t}(1+t)^d.
\]
Here the logarithm of the matrix norm of \(a_t\) grows linearly in \(t\).
The height therefore satisfies
\(H^{-(n-1)/2}\asymp e^{-(n-1)t}\), where \(\asymp\) means two-sided
comparison by positive constants. The lower bound for \(\Xi\) converts
the height estimate for exponent \(s=r\) into the order-zero estimate
at \(r\). The upper bound for \(\Xi\) converts the order-zero estimate
at \(r=s+d\) into the height estimate at \(s\). Thus the family of height
bounds for all \(s\) is equivalent to finiteness of all order-zero
seminorms on \(S\). Wallach, Theorem 4.5.3, printed p. 126.

## Passage through the connected semisimple group

Harish-Chandra's Lemma 65 gives a bound \(C\Xi(g)(1+\sigma(g))^r\) for
some \(C,r\ge 0\) under its smoothness, \(L^2\) and finiteness hypotheses.
Corollary 1 gives the full Schwartz conclusion for an \(L^2\) function
that is finite under both left and right
translation by the maximal compact subgroup and under the center of the
complex enveloping algebra. Its application here uses
\(S=SU(n-1,1)\), which is connected semisimple with finite center.
[Harish-Chandra, §1, printed p. 2][hc-setting] and
[§33, Lemma 65 and Corollary 1, printed p. 77][hc-decay].

The multiplier-one group is \(G^+=SL\), where \(L\) is the scalar circle
at the distinguished place times the product of the other unitary factors.
Indeed, multiplying a distinguished unitary matrix by a scalar with the
appropriate \(n\)-th power makes its determinant one. The compact group \(L\)
commutes with \(S\), lies in \(K_\infty\), and intersects \(S\) in the \(n\)-th
roots of unity. The subgroup \(K_S=S\cap K_\infty\) is
\(S(U(n-1)\times U(1))\), a maximal compact subgroup of \(S\). These
descriptions follow from the chart for `D.archimedeanCompact C`.
Every element of \(K_\infty\) has positive multiplier, so after dividing
by its positive real scalar factor it lies in \(SL\) and acts on \(S\)
by an inner automorphism.

Fix \(x,y\) as in the proposition. For \(l\in L\) and \(b\in S\), unitarity
gives \(f(lb)=\langle P(l)^{-1}x,P(b)y\rangle\) for
\(f(g)=\langle x,P(g)y\rangle\).
This is \(K_S\)-finite on both sides as a function of \(b\).
For finiteness under \(\mathfrak z_S=Z(U(\mathfrak s_{\mathbb C}))\), let
\(W\) be the finite-dimensional span of \(P(K_\infty)y\). The
differentiated action of \(\mathfrak z_S\) commutes with \(K_\infty\)
because its conjugation on the connected group \(S\) is inner.
Consequently \(dP(z)|_W\) ranges over a finite-dimensional space of
intertwiners by the admissibility of \(P\), and the vectors \(dP(z)y\)
span a finite-dimensional space. Right differentiation of the
coefficient applies these operators to \(y\), giving
\(\mathfrak z_S\)-finiteness in the sense of §32. [Harish-Chandra, §32, printed p. 76][hc-finiteness]

The multiplication map \(L\times S\to G^+\) is a finite covering, so
product Haar measure pushes forward to Haar measure on \(G^+\).
It is a positive multiple of \(\mu|_{G^+}\), since \(G^+\) is open.
Fubini gives an \(L^2(S)\) coefficient \(b\mapsto f(lb)\) for almost
every \(l\in L\). The good set is dense in \(L\), and continuity of
\(l\mapsto P(l)^{-1}x\) implies that its vectors span the full
finite-dimensional translate space. Choose a basis from those vectors.
Each basis coefficient satisfies Corollary 1 on \(S\). Its continuous
representative is unique because Haar measure has full support, so
the bound holds at every point. The basis coordinates of
\(P(l)^{-1}x\) are bounded on \(L\) by compactness, so a finite sum of
the basis bounds gives one constant for all \(l\). Since \(H(lb)=H(b)\),
this gives the required form of the estimate on \(G^+\).

A multiplier \(-1\) can occur only when \(n=2\) and the distinguished
place is the sole real place. Indeed, \(B_\tau^*J_\tau B_\tau=-J_\tau\)
requires the two inertia indices to be equal at every place. In this case
the coordinate swap \(w\) satisfies \(w^*Jw=-J\) and represents the second
coset \(wG^+\) in \(G_1\). It normalizes the diagonal compact subgroup
and commutes with the positive real scalars, hence normalizes \(K_\infty\).
Thus \(P(w)^{-1}x\) is \(K_\infty\)-finite and
\(f(wh)=\langle P(w)^{-1}x,P(h)y\rangle\) for \(h\in G^+\). The swap is
unitary for the standard definite form, so \(H(wh)=H(h)\). The normalized
distance comparison on this coset uses the distance of the distinguished
Cartan factor of \(h\). Taking the maximum of the two constants covers
the full norm-one group for the given Haar measure.

## Sources

- Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit
  determination of the characters*, Acta Math. 116 (1966), 1–111.
  Literature ID `harish-chandra-1966-discrete-series-ii`, SHA-256
  `3ad72529bddbfe96e537bc3f49df6aa3223169c2abbe265d858c32c48545f3d9`.
  [Original article](https://doi.org/10.1007/BF02392813)
- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, Theorem
  4.5.3, printed p. 126. Literature ID `wallach-1988-real-reductive-groups-i`,
  SHA-256 `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.

[hc-setting]: https://projecteuclid.org/journals/acta-mathematica/volume-116/issue-none/Discrete-series-for-semisimple-Lie-groups-II--Explicit-determination/10.1007/BF02392813.pdf#page=2
[hc-distance]: https://projecteuclid.org/journals/acta-mathematica/volume-116/issue-none/Discrete-series-for-semisimple-Lie-groups-II--Explicit-determination/10.1007/BF02392813.pdf#page=15
[hc-schwartz]: https://projecteuclid.org/journals/acta-mathematica/volume-116/issue-none/Discrete-series-for-semisimple-Lie-groups-II--Explicit-determination/10.1007/BF02392813.pdf#page=19
[hc-finiteness]: https://projecteuclid.org/journals/acta-mathematica/volume-116/issue-none/Discrete-series-for-semisimple-Lie-groups-II--Explicit-determination/10.1007/BF02392813.pdf#page=76
[hc-decay]: https://projecteuclid.org/journals/acta-mathematica/volume-116/issue-none/Discrete-series-for-semisimple-Lie-groups-II--Explicit-determination/10.1007/BF02392813.pdf#page=77
