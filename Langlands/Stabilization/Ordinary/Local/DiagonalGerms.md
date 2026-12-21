# Independence and change of basis for the diagonal germs

`Langlands.Stabilization.Ordinary.Local.DiagonalGermsStatement` combines
`Germs.DiagonalGermIndependence` and `Germs.StableDiagonalGermIndependence`.
These are local steps in Arthur, *A stable trace formula III. Proof of the
main theorems*, §3, printed pp. 30–31, 33–34, 36–38, (3.3)–(3.4), (3.7) and
the arguments extending (3.1) and (3.2) to singular distributions
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).

## The three conclusions

For the orbital quotient `A.Q` put $D=\mathrm{geometricAt}(A,F)$, the dual
of the local quotient at the filter $F$. Let $b_j$ be a finite basis of $D$.
The set $V$ of regular indices must detect local vanishing (`Detects`), as
required when restricting to the strongly $G$-regular locus. The comparison
is made for each fixed test on a possibly smaller neighbourhood.

For the diagonal coefficients $k(i,j)$ the assertion `Germs.DiagonalLaw`
has three parts.

1. A single linear map from coefficient vectors $z$ to tests realizes
   $\sum_j k(i,j)z_j$ as the orbital integral of the corresponding test
   near the class.
2. Two such sums agree on $V$ near the class exactly when their coefficient
   vectors agree.
3. For a linear form $C$ on $D$ and $f$ in `A.Q`, the orbital integral of
   $f$ agrees with $\sum_j k(i,j) C(b_j)$ on $V$ near the class exactly
   when $\tau(f)=C(\tau)$ for **every** $\tau\in D$.

In the last assertion one can take $C$ to be the singular defect as a
function of its distribution argument at a fixed ambient test. Recovery on
all of $D$ gives the change from $R_c$ to $\Gamma_c$, or from the stable
basis to $\Delta_{d'}$, as soon as those families belong to the respective
local duals. The equivalence requires a linear form on that space.

## Choice of coefficients

In the ordinary case the class map $p$ on regular indices admits an
`OrbitalSpace` presentation on a locally compact, totally disconnected
Hausdorff class space. The space $U$ above the stable class contains $D$
at $F=\mathrm{classFilter}(p,c)$ and has a finite basis labelled by rational
classes, each basis distribution lying in the indicated local dual. Given an
orbital germ $g$ in the sense of `IsGerm`, expand $g(A.\mathrm{eval}_i)$ in
that full basis. Its coefficients vanish for labels other than $c$. Those
labelled by $c$ are the coefficients $k$ for the stated law in the resulting
basis of $D$. Decidable equality of the labels is used to index the finite sum.

For the stable calculation one uses the orbital quotient on the auxiliary
group with stable evaluations and its whole local basis. The statement works
for any such quotient, using `shalikaCoord` in that basis. Both formulations
concern the unweighted diagonal coefficients. Identifying them in a weighted
expansion, proving detection in a given group, and patching the local
representatives are separate steps.
