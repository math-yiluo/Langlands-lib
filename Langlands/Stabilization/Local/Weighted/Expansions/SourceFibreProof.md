# Testing a coefficient on the semisimple fibre

The theorem `sourceFibre` proves `SourceFibreStatement` with the five
universe levels of the statement left free. It uses only the localization
results `ClopenTests.supported_eq_annihilator`, `sourceOver_eq` and
`stableOver_eq`, and linear algebra.

## Source and normalization

The statement concerns the spaces of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1 (2016):

- II.3.1, printed p. 279: the annihilator $\mathrm{Ann}^{\tilde G}_{\tilde M}$
  of induction
  $D_{\mathrm{g\acute eom}}(\tilde M(F),\omega)\otimes\mathrm{Mes}(M(F))^*\to
  D_{\mathrm{g\acute eom}}(\tilde G(F),\omega)\otimes\mathrm{Mes}(G(F))^*$;
- II.3.8, printed pp. 293–294: the quotient
  $(D_{\mathrm{g\acute eom}}(\mathcal O)\otimes\mathrm{Mes}(M(F))^*)/
  \mathrm{Ann}^{\tilde G}_{\mathcal O}$ of distributions supported over a
  semisimple class, and the coefficients $\rho^{\tilde G,\mathcal E}_J$ with
  values in $U_J$ tensored with that quotient;
- III.7.1, printed pp. 393–394: the proof of the proposition of II.3.8, for
  stable distributions supported over the class $\mathcal O'$.

Normalization. Mœglin–Waldspurger tensor distributions with the dual
$\mathrm{Mes}(M(F))^*$ of the line of Haar measures. As in the proof of the
lemma of II.3.1 ("On fixe des mesures sur chaque groupe", p. 279), the
Library fixes the Haar measures once: a distribution is an element of
`Dist A`, a linear form on the test quotient `A.Q` in these coordinates, and
regular orbital integrals `A.eval i` and the stable rows are taken in the same
measures. In this normalization every step below is an equality of subspaces
or a linear identity. No measure factor or other scalar appears: the
diagonal stable rows have coefficient $1$, and the transport `changeFibre`
is $e\otimes\mathrm{id}$.

## Support over a finite set of parameter values

The private lemma `clopen_fibre` says: for clopen cutoffs
`P : ClopenTests A X T` with `T` zero-dimensional and Hausdorff and a finite
set $S\subset T$,
`P.supported S = geometricAt A (supportFilter P.index S)`.
`ClopenTests.supported_eq_annihilator` writes the left side as the
annihilator of
`P.away S` $=\bigcap_{c\in S}$ `vanishing A (classFilter P.index c)`, and
`geometricAt` is by definition the annihilator of
`vanishing A (supportFilter P.index S)`. The two subspaces of tests agree:
a test vanishes eventually along each filter `classFilter P.index c`,
$c\in S$, exactly when it vanishes eventually along their supremum
`supportFilter P.index S` (`Filter.eventually_iSup`).

For the source side, `sourceOver_eq` uses the Jordan parameter, the orbit
representatives and the hypothesis that `P.value` cuts out $O$ on twisted
semisimple elements to give
`sourceOver M O = (sourceTests M.d P).supported S`; `clopen_fibre` then
turns this into `geometricAt M.tests (supportFilter (sourceTests M.d P).index S)`.

For the stable side, `diagonal_fibre` shows
`stableFibre p (diagonalRows A) = geometricAt A p` for every filter `p`.
Since `stableFibre p s` is `geometricAt A p ⊓ stableDual A s`, it suffices
that every distribution annihilating `vanishing A p` annihilates
`stableKernel A (diagonalRows A)`. The diagonal row at `i` is
`A.eval i` (`Finsupp.linearCombination_single`), so a test in this kernel
vanishes at every regular index, hence eventually along `p`. After rewriting
with `diagonal_fibre`, `stableOver_eq` and `clopen_fibre` applied to
`stableTests Y.s P`, whose parameter is read downstairs through the central
projection, give the stable equality.

## Testing commutes with transport

After substituting the equality `D = D'`, `changeFibre h r e` reduces by
definition to `TensorProduct.congr e (LinearEquiv.refl ℂ _)`. Both sides of
the identity are additive in the tensor $x$, so induction on tensors
(`TensorProduct.inductionOn`, with cases for pure tensors and sums) reduces
it to $x=u\otimes[d]$. The quotient map is surjective, so $[d]$ is the class
of some $d\in D$. Testing $u\otimes[d]$ at $f$ unfolds by definition to
$d(rf)\,u$, and the remaining identity $d(rf)\,e(u)=e(d(rf)\,u)$ is
linearity of $e$.
