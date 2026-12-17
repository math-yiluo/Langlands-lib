# One local test for three finite families

`Langlands.Endoscopy.Outer.LocalTestStatement` combines the split
calibration, the construction with Shalika germs and the descent criterion
for the matrix model `OrbitalModel`. It is conditional on local analytic
inputs. The output is one matching triple of Schwartz–Bruhat functions
with specified full traces. Neither a packet character relation nor a
component-group label occurs in the statement.

## Setting

The field is locally compact, nontrivially normed, ultrametric and of
characteristic zero. `Normalized` requires multiplication by a nonzero
scalar to have additive Haar modulus its norm. Fix a continuous nontrivial
additive character $\psi$ and a nonzero $\varpi$ of norm less than one.
Set $n=a+b$ and $\lambda_k=\varpi^{2k}$. The groups $L,H,K$ and their
Haar measures, norm fibers, transfer factors and orbital integrals are
those of `Matrices` and `OrbitalData`. In particular the reflection
negating the trace-zero coordinate is the specified outer element.

The three Lie spaces are matrix skew spaces of types $B_n,C_a,C_b$.
The first models the Lie algebra of the connected centralizer of the
reflection. Its defining odd form is similar to the restriction of the
even form to the positive eigenspace of the reflection. The others are
the Lie algebras of the two symplectic groups. Lie comparison points are
pairs $(Y,Z)$ in these latter spaces with $T P_Y P_Z$ squarefree, where
$P$ denotes characteristic polynomial.

## Inputs

`Matrices.Descent` supplies the orbital families, maps of test spaces and
comparison coordinates. The hypotheses constrain them as follows.

* `Geometric` requires the chosen nilpotent functionals to vanish on tests
  vanishing on the one-block nilpotent locus, and the others to vanish on
  tests vanishing on the nilpotent cone. In matrix size zero the empty
  matrix is allowed. The three orbital functionals at $(Y,Z)$ are carried
  by the fibers with polynomials $T P_Y P_Z,P_Y,P_Z$. Inside the chart,
  a coordinate $(Y,Z)$ at depth $k$ must exponentiate after scaling by
  $\lambda_k$ to the target pair. `ExpPair` requires convergence of the
  matrix exponential series with the specified sum.
* `SplitComparison` uses the `Pinned` evaluations and split orbital
  formulas of `PinnedPhaseStatement`. The group pairs on the split ray
  must eventually be exponentials of the corresponding Lie pairs, with
  norm representative diagonal of entries $z_i,1,z_i^{-1},-1$ in the
  two halves of the orthogonal model.
* `LieTransfer` uses multiplication by $\lambda_k$ on Lie pairs. Assume
  the three germ laws, stable limits on all target rays, transfer to finite
  sums of tensors and intersection of spectral cutoffs as specified in
  `PureTransferStatement`. Assume also compatibility of matching Lie tests
  with inverse Fourier transformation. This includes the Fourier constant
  for the chosen forms. The forms $\frac12\operatorname{tr}(XY)$ restrict
  on the split diagonal tori to the dot products in the independent
  coordinates, and opposite root spaces pair in hyperbolic planes.
* `LocalLifts` requires Fourier transformation with the above form, $\psi$
  and an additive Haar measure on each Lie space. For rank $r$ it requires
  the contraction
  $$
    S_k f(X)=|\lambda_k|^{-r(r+1)} f(\lambda_k^{-1}X)
  $$
  and orbital scale $|\lambda_k|^{-r}$. Indeed the dimension is
  $r(2r+1)$. The Jacobians are $|2|^{-n},1,1$. In the orthogonal Lie
  algebra the complement of the fixed algebra consists of the directions
  mixing the exceptional negative line with its orthogonal complement.
  These $2n+1$ directions have eigenvalue $-1$ under the involution,
  including one torus direction. Thus
  $D(\theta)^{-1/2}D_T(\theta)^{1/2}=|2|^{-n}$.
  Assume the individual Fourier inversion and homogeneity laws and the
  `Inside` and `Outside` formulas of `DescentStatement` for the actual
  group orbital functions in `OrbitalModel`. On the source the lifted
  contracted tests must eventually vanish on the identity component.
* The three finite families consist of admissible irreducible classes.
  `evaluates` uses their model representations and the character
  distributions for the Haar measures of $L,H,K$. Assume `Expands`
  separately for each family, with regular coefficients $|2|^{-n}u_j$,
  $v_j$, $w_j$ respectively. These expansions concern **all** Lie tests.
  When applying the criterion to genericity one needs separate
  identifications of these coefficients, including their vanishing on
  nongeneric representations.

These inputs are sufficient conditions. In particular the support
conditions do not construct canonical orbital measures, and the formulas
for the split comparison do not follow merely from a transfer theorem
up to a scalar of modulus one.

## Conclusion and argument

There are tests $f,h,k$ with $f$ zero on $L^\circ(F)$ and with the
normalized twisted sum of $f$ equal to the product of the stable sums
of $h,k$ at every regular comparison. Their full traces are $u,v,w$.
Apply `PinnedPhaseStatement` to evaluate the leading germs, then
`PureTransferStatement` to produce a single matching Lie tensor isolating
the three chosen nilpotent integrals. The orbital scales multiply by
$n=a+b$. The Jacobians in the expansions are precisely those of the
charts, so `DescentStatement` applies. Replacing its orbital functions by
the three explicit sums gives the asserted matching relation.

## Sources

* S. Varma, *On descent and the generic packet conjecture*, Forum Math.
  29 (2017), `varma-descent-generic-packet-2017-pdf`, SHA-256
  `e906413801aee07fff242bd82c757bdd4cfa6741a8190dffd219db63d289199a`,
  Proposition 3.9 p. 120, Proposition 3.21 and Lemma 3.26 pp. 125–126,
  (4.4) and Notation 4.14 p. 129, Theorem 5.30 pp. 143–144, Remarks
  6.1–6.4 pp. 144–145, Lemma 6.7 p. 146 and Remark 6.23 p. 151.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
  relations and co-tempered A-packets of classical groups*,
  arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  p. 17 and (ECR2) pp. 22–23 for the coset and test conventions.
