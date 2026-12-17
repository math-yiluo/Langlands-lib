# The signed Jacquet integral for the minimal type of $\mathrm{GL}_2(\mathbb C)$

Write $m=(a,b)$ with $a,b\in\mathbb Z$, $a>b$, and $d=a-b$. The theorem
`Langlands.Endoscopy.Real.MixedRankTwo.rankOnePhase` derives `RankOnePhaseStatement`
from two inputs.

* `FourierEvaluationStatement` in `MixedRankTwoFourier` gives an entire
  continuation formula for scalar Fourier moments and integrability of a
  logarithmic Laplace kernel.
* `MinimalTypeMultiplicityOneStatement` in `CompactTypeScalar` gives the
  scalar action of a compact intertwiner with image in the induced model.

Only the first input is needed for `ratio_spectralPhase`, which identifies
the Jacquet quotient with `spectralPhase m` and checks its central square.
`RankOnePhaseStatement` quantifies over a minimal-type vector, a functional
realizing the Jacquet values and a Whittaker-normalized twisted intertwiner.
The implication proves no existence assertion for these objects.

This is a calculation in the upper triangular model with right translation.
The normalization $\ell T=\ell$ on the standard module comes from AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
v3, §§1.3–1.4, printed p. 18 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The following derivation uses the angular induction, signed representative
and Jacquet functional of `AngularPrincipalSeries` and `ComplexJacquetIntegral`.

## The open cell

Put $r=(1+|z|^2)^{1/2}$. The matrix identities `upper_val`, `signedJ_val`,
`compactPart_unitary`, `compactPart_det` and `factor_cell` give

$$
n(z)=\begin{pmatrix}1&z\\0&1\end{pmatrix},\qquad
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
J n(z)=\operatorname{diag}(r^{-1},r)\,n(-\bar z)\,\kappa(z),
\qquad
\kappa(z)=\frac1r\begin{pmatrix}-\bar z&1\\-1&-z\end{pmatrix}\in SU(2).
$$

At this positive diagonal the angular characters are trivial. The
normalized inducing factor is $r^{-2}$ (`inducing_factor`). By `highest_two`
the compact restriction of the highest vector $f$ is
$k_{11}^d\det(k)^b$ in one-based indices. Both $\kappa(z)$ and $\kappa(z)J$
have determinant one, and their upper left entries are $-\bar z/r$ and
$-1/r$. Consequently

$$
f(Jn(z))=\frac{(-\bar z)^d}{r^{2+d}},\qquad
(R(J)f)(Jn(z))=\frac{(-1)^d}{r^{2+d}}.
$$

`IsReversedVector m g` requires $g$ in the induction with weights $(b,a)$
and compact restriction $k\mapsto (Jk)_{11}^d\det(Jk)^b$. Since
$(J\kappa(z))_{11}=-1/r$, this vector has the second cell value as well.

## From Haar measures to continuation

Use $\psi(z)=\exp(2\pi i(z+\bar z))$ and the self-dual measure $2\,dx\,dy$.
The auxiliary `jacquet` is

$$
Q_f(u)=\int_{\mathbb C} f(Jn(z))\,(1+|z|^2)^{-u}\,\psi(-z)\,2\,dx\,dy .
$$

For the standard section with exponents $s=(s_0,s_1)$, `modulus_cell`
computes the trailing Gram determinants of sizes $0,1,2$ as $1,r^2,1$.
Their successive quotients are $r^{-2}$ and $r^2$, so `section_cell`
gives the displayed deformation with $u=s_0-s_1$. There is one upper root.
Evaluation at that root preserves product volume, and the conjugate of the
unipotent character is $\psi(-z)$. Thus `jacquetIntegral_eq` proves

$$
\operatorname{jacquetIntegral}(\psi,f,s)=\tfrac12 Q_f(s_0-s_1).
$$

The factor $1/2$ converts the self-dual measure to ordinary area. In the
notation $F_j(u)=$ `fourier d j u`, `jacquet_top`, `jacquet_translate` and
`jacquet_reversed` prove

$$
Q_f(u)=(-1)^d F_d(u),\qquad Q_{R(J)f}(u)=Q_g(u)=(-1)^d F_0(u).
$$

These identities of Bochner integrals use the same total integral convention
on both sides. The analytic evaluation applies on $\operatorname{Re}u>0$.
For $j=d,0$, `continuedMoment` is the function

$$
s\longmapsto \tfrac12(-1)^d\,\operatorname{transformed}(d,j,s_0-s_1).
$$

`analytic_continuedMoment` composes the entire formula with the difference
of coordinate projections. `continuation` checks agreement on the Jacquet
cone and hence supplies `IsJacquetContinuation` for the indicated vectors.
`jacquetFunctional_eq` evaluates the continuation at zero. No convergence
of the original integral at zero is required.

## The phase and its direction

`HasJacquetValues f A B` means that for a single nonzero complex scale
$\alpha$, the limits as real $u\downarrow0$ of $\alpha Q_f(u)$ and
$\alpha Q_{R(J)f}(u)$ are $A$ and $B$. Taking $\alpha=1/2$ and using
`fourier_limit`, `functional_values` supplies this condition for the Jacquet
functional. Reflection of the Laplace kernel and positivity at a real
parameter enter through `phase_of_limits` in `MixedRankTwoFourier`.
`restriction` then gives $B\ne0$ and $A=(-i)^d B$.

If $R(J^{-1})Tf=c f$, then $Tf=cR(J)f$. Applying $\ell T=\ell$ gives
$c=A/B=(-i)^d$. The lemma `phase` checks this implication on functions
for any linear functional with the stated limits. In the induced representation
`rankOnePhase` uses `exists_actsOnMinimalTypeBy` and `scalar_eq_jacquetRatio`
to identify the scalar on the entire minimal type. The square check
`phase_sq` retains the signed integral lower weight, since

$$
((-i)^d)^2=(-1)^{a-b}=(-1)^{a+b}=\omega_m(-1),\qquad J^2=-1.
$$

For a simple intertwiner mapping $f$ to $\beta g$ in the reversed model,
the convention $\ell_{\rm rev}(M f)=C\ell(f)$ gives the equation
$\beta B=C A$. `forward_coefficient` for one-sided limits and
`jacquet_forward_coefficient` for the continued values deduce $C=\beta i^d$.
The reversed coefficient here uses the same character, representative and
measure. The action of a specific simple intertwiner on $f$ remains a
hypothesis of this comparison.
