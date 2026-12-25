# Proof for the projected correction coefficients

`projectedCorrection_spec` proves `ProjectedCorrectionStatement` of
`Langlands.Stabilization.Local.WeightedReal.ProjectedCorrection`. In
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.6.2, p. 567, the recursion (4) is built from the coefficients
\(r^{\tilde L'}_{\tilde L}(\gamma,\exp(H_L),B)\), and the authors note after
it that the resulting function lies in the space of logarithmic functions
of V.6.1, pp. 564–565. The theorem gives this calculation for the
root-product model of these coefficients: the projected forms and the
positivity of the bases, the logarithmic membership of the root sums, their
value one on the diagonal, and their identification with the chamber
coefficients under the volume expansion of II.3.2.

The proof starts from `mem_leviSpaces_iff`: every \(L\) in
`leviSpaces R a` satisfies \(L\le a\) and is a Levi space of `R`.

## Projecting the roots

For a root \(\beta\) of the ambient system, the pairing of its restriction
to \(L\) with \(H_L\) equals the pairing of its restriction to \(a\) with
\(H_L\). Both are \(\langle\beta,H_L\rangle\), since \(L\le a\).
`pull_restricted` proves this identity of forms: `pullRoot` of the
restriction to \(L\) is `paramProj a L` of the restriction to \(a\). If
the restriction to \(L\) is nonzero, evaluating the pulled-back form on
that vector itself gives its squared norm, so the form is nonzero.
`pull_mem` concludes that it lies in `projectedForms R a`, the nonzero
forms \(H\mapsto\alpha(H_L)\) of V.6.1.

Regularity of \(H\) and the nonzero scale \(t_\alpha\) give a nonzero
argument \(x=t_\alpha\alpha(H_L)\). Injectivity of the real exponential
then gives \(|\exp x-\exp(-x)|>0\) (`base_pos`).

## Logarithmic membership

The logarithm of `realRootBase` at a projected form is one of the
generators `factor` of the algebra `logFunctions R a`, which is defined by
`Algebra.adjoin` (`log_mem`). The roots vanishing on \(K\), `rootsAt R K`,
are roots of `R`. So every nonzero restriction occurring in a summand of
`projectedRootSum` is a nonzero restricted root of `R` on \(L\), and its
factor \(q_\alpha\log b_\alpha/2\) is a complex multiple of a generator.
Closure of the subalgebra under scalar multiplication, finite products and
finite sums gives `gram_mem`. This part uses no assumption on \(K\).

## Diagonal normalization

For \(K=L\) the required cardinality \(\dim L-\dim L\) is zero. The only
such subset is the empty set (`Finset.powersetCard_zero`). Its
`gramVolume` is the square root of the determinant of the empty matrix,
which is one (`Matrix.det_isEmpty`), and the empty product is one. So
`projectedRootSum R a L L q t = 1`.

## Specializing the volume expansion

Write \(K\) as the flat `leviSpaceOf R p` through a point \(p\). The roots
vanishing on \(K\) are precisely those orthogonal to \(p\)
(`roots_at_pairing`). By `leviRoots_posSet_eq_filter` and
`isRootSet_leviRoots_posSet` they form a root set, and its central space
is \(K\). The space \(L\) is still a Levi space of this smaller system,
because every root vanishing on \(L\) also vanishes on \(K\)
(`inner_flat`). `leviCorrection R L K` is by definition the value
`familyZeroValue` of the chamber family for `rootsAt R K` on \(L\).
`chamber_eq` applies the assumed `RootExpansionStatement` to this root
set, the space \(L\), the coefficients \(q\) and the bases
\(b_\alpha=\) `realRootBase R a L t H α`, for each regular \(H\), and
replaces the central space by \(K\). The result is `projectedRootSum`,
with the spectral half in each root factor.
