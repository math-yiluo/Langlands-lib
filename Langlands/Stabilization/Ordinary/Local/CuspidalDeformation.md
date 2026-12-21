# Singular values on cuspidal tests

`Langlands.Stabilization.Ordinary.Local.CuspidalDeformationStatement`
joins two lemmas in the `Germs` namespace. Both concern a nonarchimedean
local field \(F\) of characteristic zero, a split torus \(T=(F^\times)^I\)
in finitely many coordinates and a finite set \(S\) of nonzero integral
characters. General position means that \(\alpha(a)\ne1\) for every
\(\alpha\in S\).

## Power savings

Use `Endoscopy.Weighted.LogGerm.Equivalent`. The nonnegative radius \(d\)
tends to zero at \(1\) and is bounded near \(1\) by a positive multiple
of the sum of the coordinate distances to \(1\) in the residue-normalized
absolute value. Two functions are equivalent when their difference is
\(O(d(a)^r)\) for some fixed \(r>0\) on each domain
\[
 |\alpha(a)-1|_F>t\,d(a)\qquad(\alpha\in S),
\]
with \(t>0\) arbitrary. The implicit constant and neighborhood may depend
on \(t\). `GenericConstant` says that a constant equivalent to zero is zero.
This special case of logarithmic germ rigidity works in all residue
characteristics.

## A fixed cuspidal test

`CuspidalDeformation` uses quotient test spaces \(A.Q,M.Q,B_p.Q\) and
constant term maps \(C_p:A.Q\to B_p.Q\) indexed by proper Levis.
Let \(f\in A.Q\) lie in every \(\ker C_p\). Write \(D(a)\) for the scalar
under comparison on this test, with unshifted value \(D(1)\).
Suppose that for \(a\) near \(1\) in general position the following hold.

* A distribution \(\gamma_a\) on \(M.Q\) factors through the local
  quotient for a filter \(H_a\). A locus \(V_a\) detects vanishing there.
* There is a test \(\phi_a\in M.Q\) with \(D(a)=\gamma_a(\phi_a)\)
  and with zero orbital evaluations eventually along \(H_a\) on \(V_a\).
* The correction \(\rho_a\) on \(A.Q\) belongs to
  \(\sum_p\operatorname{im} C_p^*\).

If \(D(a)\) is equivalent to \(D(1)+\rho_a(f)\), then \(D(1)=0\).
Both the representing test and its neighborhood can vary with \(a\).
The condition on \(\rho_a\) allows any finite sum of induced distributions.

## Origin and use

Arthur, *A stable trace formula III*, §3, pp. 31 and 36, uses comparison
on cuspidal tests for the elliptic unipotent terms. Proposition 10.3 of
his *On the transfer of distributions: weighted orbital integrals*,
pp. 102–104, concerns the regular elliptic input. For the singular step,
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I,
II.2.10 and III.7.4, passes through equisingular distributions and then
uses the expansions II.3.2 and II.3.9. In the difference in III.7.4(3),
after cancellation of the intermediate Levis, the top terms are induced
distributions evaluated on the ambient test. For cuspidal \(f\) each
such term vanishes. Thus the constant can be extracted without separating
the different logarithmic lattice classes. This is a fixed-test deduction
from that form of the expansion.

The lemma leaves the equisingular representation, vanishing on the
detecting locus and the indicated expansion as hypotheses. It does not
extend Proposition 10.3 to nonelliptic regular elements or assert the
expansion for any particular group.
