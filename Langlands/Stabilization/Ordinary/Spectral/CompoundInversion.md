# Inversion of the translated sums at height zero

Arthur, *A stable trace formula I*, §6, pp. 83–85, (6.1)–(6.5),
defines the proper sum and the quasisplit residual, and discusses
inversion with data over \(F_V\). The spectral construction, Local
Theorems 2 and 2′ and (6.6) are on pp. 88–89. This module gives a
conditional comparison on ordinary unitary classes. It uses the
ordinary characters of §3, pp. 38–39, and the semi-global transfer
of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.4.6–8, pp. 1197–1200.

## Completing one principal term

Fix a `CompoundDescent` and a `Partial` family of stable limits.
`PrincipalGap` permits all translates to be known, or exactly one
missing translate \(j\) of weight one. Suppose zero lies in the
closure of the regular set and the local comparisons hold eventually
along that set. The latter comparisons range over the places, local
Levis, heights and orbital classes of `PlaceComparison`.

`missing_limit` subtracts the known limits from
`endoscopic_limit_of_local`. In the singleton case the remaining sum
is the branch \(j\) and its limit is the residual. If the transferred
test is zero, `branch_zero` gives zero for every value of that branch.
Uniqueness of the limit then shows that the residual annihilates the
kernel of transfer. In `exists_full` a linear section of the transfer
onto its image gives a functional there. Extending it to the target
orbital quotient supplies the missing stable form. All known stable
forms are retained. `unique_on_transfer` proves uniqueness on
transferred classes, with no uniqueness assertion outside the image.
`full_eq` compares the sum of all these limits with the limit of the
full endoscopic sum.

## The two endpoints

`CompoundBranch` packages one such comparison. The constructor
`ofUnitary` obtains the local equalities under the unitary-centre
hypothesis using `semiGlobalTransfer`, with the hypotheses of
`PlaceComparison` including its local transfer families.

For a fixed inducing Levi \(M\), coverage in `CompoundDescent`
supplies a lower endpoint mapping to \(M\). The recursion there is
ordinary trace. `inducing_limit` evaluates the limit of the lower
invariant expression on a test \(g\) as
\(\sum_\rho \delta(\rho)t_\rho(g)\), where \(t_\rho\) denotes the
ordinary trace on \(M\). At the upper endpoint `transferred` sums
the full family of stable forms after transfer, with elliptic weights.
Transporting the ambient test \(f\) along the identification of
Levis gives `transferred_eq`,
\[
 \mathrm{transferred}(f)=
 \sum_{\rho\in\mathrm{supp}(\delta)}
     \delta(\rho) I_M(\rho,f).
\]
Both calculations use the same finitely supported row \(\delta\).

## Inverting with local data

For each class \(\pi\) to be recovered, `CompoundInversion` selects
a finite family of branches. At the inducing Levi, it requires a
matching test for each branch with stable character equal to the
lower limit. The vanishing of the stable characters on such matches
must detect the vanishing of \(t_\pi\). Uniqueness of the limits and
`inducing_limit` give the unweighted row identities of `LocalInversion`.

`endoscopic` applies the resulting inverse to the upper transferred
sums. Under the kernel algebra hypothesis of `interpolateLevi`,
`endoscopic_eq` now follows from `LocalInversion.recover` applied to
\(\rho\mapsto I_M(\rho,f)\). The recovered linear form is independent
of the chosen comparison data. `endoscopic_expansion` applies this
at every class in the support of a further branch to obtain
\[
 \mathrm{transferred}(f)=\sum_{\rho\in\mathrm{supp}(\delta)}
      \delta(\rho) I^{\mathcal E}_M(\rho,f).
\]
This last branch need not be one of the rows used for inversion.

The argument requires the specified test identifications, descent
data, weighted and stable limits, and detecting local families.
It neither constructs them in general nor asserts that global
elliptic data suffice for inversion. It treats the finite unitary
rows at height zero. Arbitrary local heights and extension to other
spectral parameters require separate comparisons.
