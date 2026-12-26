# Naturality of paired operators on restriction

`Langlands.Endoscopy.Tempered.leviNaturality` proves
[`LeviNaturalityStatement`](LeviNaturalityStatement.md) at all universe
levels `m`, `v`, `j` of the group, the representation spaces and the finite
index type. The statement isolates the compatibility used in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
§1.10 p. 30 and Remark D.2.2 p. 182, when the paired operator on the full
Levi is tested on its identity component. The proof below follows the
outline given on the statement page; it uses only the trace hypothesis, the
twisting equivalences and the determination of extensions by their twisted
characters, and it needs no special choice of representative of the
nontrivial coset of \(H\).

Throughout, \(\chi(g)=1\) for \(g\in H\) and \(\chi(g)=-1\) otherwise, so
\(H\) is the kernel of \(\chi\) and \(\chi^2=1\).

## Transporting the operators through the twist

Choose for every index \(b\) an equivalence
\(D_b:\pi_b\simeq\chi\otimes\pi_{\delta b}\). It satisfies
\[
  D_b\,\pi_b(g)=\chi(g)\,\pi_{\delta b}(g)\,D_b
\]
(`twist_move`). The private definition `transportSign` forms
\[
  B_b=D_b^{-1}A_{\delta b}D_b .
\]
Since \(\chi(\theta g)=\chi(g)\), the two scalars \(\chi(g)\) and
\(\chi(\theta g)\) cancel and \(B_b\) intertwines \(\pi_b\) with
\(\pi_b\circ\theta\), so it is again an extension for \(\theta\).

`trace_transportSign` computes its twisted distribution:
\[
  \operatorname{tr}\bigl(\pi_b(f)B_b\bigr)
  =\operatorname{tr}\bigl(\pi_{\delta b}(\chi f)A_{\delta b}\bigr).
\]
Admissibility of \(\chi\otimes\pi_{\delta b}\) follows from that of
\(\pi_b\) by `Langlands.isAdmissible_of_equiv`. The theorem
`Langlands.BaseChange.twistedDistribution_eq_of_equivalent` moves the trace from
\(\pi_b\) and the conjugated operator to \(\chi\otimes\pi_{\delta b}\) and
\(A_{\delta b}\). In the integrated operator of the twisted representation
the factor \(\chi(g)\) multiplies the action. It can be moved to the test
function, which gives the integrated operator of \(\pi_{\delta b}\) at the
weighted test `Character.weightedTest χ hloc f`.

## Equality of the two families

For every test \(f\), the hypothesis \(T(f)=T(\chi f)\), reindexing the
finite sum by the permutation \(\delta\) (`Equiv.sum_comp`) and the formula
above give
\[
  \sum_b\operatorname{tr}\bigl(\pi_b(f)A_b\bigr)
  =\sum_c\operatorname{tr}\bigl(\pi_c(\chi f)A_c\bigr)
  =\sum_b\operatorname{tr}\bigl(\pi_b(f)B_b\bigr).
\]
Thus the unit-weight extension characters of \(A\) and \(B\) agree on all
tests. `Langlands.Endoscopy.Tempered.extensionDetermination`, which proves
`ExtensionDeterminationStatement`, is applied with unit weights and the
spanning set of all tests. It uses the continuity and finite order of
\(\theta\), irreducibility, admissibility and pairwise inequivalence, and
gives \(A_b=B_b\) for every \(b\). Equivalently,
\[
  D_bA_b=A_{\delta b}D_b .
\]

## Intertwiners of the full representations

If \(p:\pi_b\to\pi_c\) intertwines the full actions, then
\(pA_b=A_cp\). For \(b\ne c\), irreducibility
(`Representation.IsIrreducible.bijective_or_eq_zero`) makes \(p\) either
bijective, contradicting the inequivalence of \(\pi_b\) and \(\pi_c\), or
zero. For \(b=c\), `Langlands.admissibleSchur_scalarEndomorphism` makes \(p\) a
scalar, which commutes with the linear map \(A_b\).

## Splitting an intertwiner of the restrictions

Let \(p:\pi_b\to\pi_c\) intertwine the actions of \(H\) only. The private
lemma `components` produces \(q\) such that \(p+q\) intertwines the full
actions and \(p-q\) intertwines \(\pi_b\) with \(\chi\otimes\pi_c\). If
\(H=M\), take \(q=0\). Otherwise fix any \(e\notin H\) and put
\[
  q=\pi_c(e^{-1})\,p\,\pi_b(e).
\]
For \(g\in H\) the element \(ege^{-1}\) has \(\chi\)-value \(1\), so it
lies in \(H\) and \(q\) also intertwines on \(H\). For \(g\notin H\), both
\(eg\) and \(ge^{-1}\) lie in \(H\), and
\[
  q\,\pi_b(g)=\pi_c(g)\,p,\qquad p\,\pi_b(g)=\pi_c(g)\,q .
\]
Adding and subtracting these relations gives the two claims, since
\(\chi(g)=-1\) for \(g\notin H\).

## Assembling the proof

The full-intertwiner case applied to \(p+q\) gives
\((p+q)A_b=A_c(p+q)\). The composite \(D_c(p-q):\pi_b\to\pi_{\delta c}\)
intertwines the full actions: the two factors \(\chi(g)\), one from
\(p-q\) and one from \(D_c\), multiply to \(1\). The full-intertwiner case
and \(D_cA_c=A_{\delta c}D_c\) give
\[
  D_c(p-q)A_b=A_{\delta c}D_c(p-q)=D_cA_c(p-q),
\]
and injectivity of \(D_c\) gives \((p-q)A_b=A_c(p-q)\). Adding the two
identities yields \(2\,pA_b=2\,A_cp\). Cancelling \(2\) in \(\mathbb C\)
proves `NaturalOn H π A`.
