# Two-sided geometric transfer

Arthur, *A stable trace formula I. General expansions*, §5, pp. 74–75,
equations (5.3)–(5.5), and pp. 77–78, gives the expansion of the transferred
linear form, its inverse, and the two adjoint relations. `TransferRowsStatement`
is their geometric coordinate form at a finite set of places, given the two
bases of `DistributionBasis`.

Write $T_{\delta\gamma}=\Delta(\delta,\gamma)$ for `transfer` and
$R_{\gamma\delta}=\Delta(\gamma,\delta)$ for `inverse`. Each row vanishes
outside the semisimple part of its index. On every test the assertion is
$$
 f_G^{\mathcal E}(\delta)=\sum_\gamma T_{\delta\gamma}f_G(\gamma),
 \qquad
 f_G(\gamma)=\sum_\delta R_{\gamma\delta}f_G^{\mathcal E}(\delta).
$$
The two products satisfy $RT=1_\Gamma$ and $TR=1_{\Delta^{\mathcal E}}$.
The right sides are written entrywise using `Finsupp.single` with value one.
Each sum runs over the finite support of the first row in the product.
In particular, the second identity includes all extended indices, even
those outside the stable subset. No complex conjugation occurs.

The hypotheses specify the two bases in the same spaces of linear forms.
This result concerns their coordinate matrices. Identifying the forms with
the transfers from auxiliary endoscopic groups and proving compatibility
with products of local factors are separate matters.
