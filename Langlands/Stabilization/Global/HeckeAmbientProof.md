# Proof of joint spectral support on the ambient twisted linear group

`heckeAmbient` proves [HeckeAmbientStatement](HeckeAmbient.md), the support implication on the twisted linear side that Arthur, *The Endoscopic Classification of Representations*, §3.4, pp. 145 and 150, uses in passing from (3.4.1) to (3.4.10). Compare Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, p. 97, (4.3.22)–(4.3.23). The implemented proof is a formal deduction from the hypotheses of the statement and does not follow a printed argument. The proof uses the hypotheses of the statement: `FixedRadiusStatement`, which is only passed on to `HeckeJointStatement`, then `HeckeJointStatement`, `HeckeLevelsStatement`, `P.Classifies M`, the level and global expansions `ExpandsAt Z.V I U` and `Expands Z.V I U C`, and at each level $S\supseteq V$ a joint realization `J` with `H.AtRadius J t I` and `H.GLLabels P M J`. The second conjunct of `HeckeJointStatement` (the regrouped class components) is not used.

## A nonzero level coefficient

Fix a level $S\supseteq V$, a test $f$ at level $S$ and a family $b$ with $U_S(f)(b)\neq 0$. The proof shows that $b$ is automorphic at $S$ and that exactly one parameter $\psi$ satisfies $t(\psi)=t$ and $c(\psi)$ = `classOf b`.

- Choose `J` with `H.AtRadius J t I` and `H.GLLabels P M J`. Apply `HeckeJointStatement` to the stage $Z$, the level $S$, `J`, the datum `H.B`, the proper terms `H.terms S` and the tests `H.test (includeLevel f)`. The other hypotheses are `H.central`, `H.theta`, the expansions, and the fields `omega`, `mainBound`, `properBound`, `trace`, `eigen` and `finite` of `AtRadius`. Each field has exactly the form the statement requires, since `H.joint J f a` is by definition the zero-height coefficient of the label of `a`, and the proper pairs of `H.family` are by definition the index type of the proper terms.
- From the first conjunct at $f$ and $b$ the proof keeps only the `HasSum` part: the joint terms `H.joint J f a`, for $a$ in the fibre `J.fibre id t b`, sum to $U_S(f)(b)$. If all of these terms were zero, the function summed would be $0$. By uniqueness of sums (`HasSum.unique` with `hasSum_zero`), $U_S(f)(b)=0$, a contradiction. So some $a$ in the fibre has `H.joint J f a ≠ 0`. Membership in the fibre means `J.radius a = t` and `J.family a = b`.
- Since `H.joint J f a ≠ 0`, `GLLabels` supplies three facts. The family of $a$, hence $b$, lies in `Z.U.CAutAt M S`, which is the automorphic support. Every highest weight of the identified infinitesimal character of $a$ has imaginary norm `J.radius a`. Every $\psi$ with $c(\psi)$ = `classOf (J.family a)` has `P.weight ψ` as a highest weight of that character.
- The class `classOf b` has underlying class `b.val.toClass`. Since `b.val ∈ Z.U.CAutAt M S`, this class lies in `Z.U.CAut M`. The second part of `Classifies` gives $\psi$ with $c(\psi)$ = `classOf b`. Then `P.weight ψ` is a highest weight of the character of $a$, so `J.radius a` is `imaginaryInfinitesimalNorm K N (P.weight ψ)`, which is $t(\psi)$ by definition. Hence $t(\psi)=t$.
- Uniqueness: another $\psi'$ with $c(\psi')$ = `classOf b` equals $\psi$ by the injectivity of $c$, the first part of `Classifies`.

This gives `AutomorphicAt Z.V M U` and the uniqueness statement for level coefficients.

## A nonzero global coefficient

Let $f$ be a global test and $c$ a class with $C(f)(c)\neq0$. The test space `Z.D.space` requires a Hecke bound for $f$. The second conjunct of `HeckeLevelsStatement`, for this bound and the set $V$, gives a level $S\supseteq V$ whose level space contains every test with that bound. So $f$ is the inclusion of a test $g$ at level $S$. The `group` field of `Expands` gives $C(f)$ = `Finsupp.mapDomain classOf` $(U_S(g))$. By `Finsupp.mapDomain_support`, $c$ = `classOf b` for some $b$ in the support of $U_S(g)$. The level case then gives the unique parameter.

## The component off the simultaneous image

Suppose `P.Occurs t c` fails. For a global test $f$, `Z.component id C c` at $f$ is the coefficient of $c$ in `Finsupp.mapDomain id (C f)`, which is $C(f)(c)$ by `Finsupp.mapDomain_id`. If it were nonzero, the global case would give $\psi$ with $t(\psi)=t$ and $c(\psi)=c$, which is `P.Occurs t c`. So the component is the zero linear form.
