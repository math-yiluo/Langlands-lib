# Normalized Weyl operators in a common outer Levi at zero

`Langlands.Endoscopy.GenericIntertwining.normalizedStep` proves
[`NormalizedStepStatement`](NormalizedStep.md). For two refinements `S` and
`T` of the same outer parabolic and a Weyl representative in its Levi, the
ambient operator at zero is the induction of the inner operator,

$$
R(0)=\mathrm{induce}(J(0)).
$$

The proof uses the common normalizing scalar, the measure comparison and the
regularity of the given coefficient families. It compares the operators
first where the integral formulas hold and then at zero.

## Comparing the integrals

Work on a punctured neighbourhood of $s$ where the `ambient` and `inner`
fields of `Refinement.StageLine` hold and $r(z)\ne 0$. The inner integral
uses the pushforward of the ambient measure under `S.weylQuotientEquiv T w`
by the assumed measure equality. Thus
[`Refinement.eq_induce_of_hasWeylIntegral`](WeylStepIntegral.md) applies to
the scaled intertwining maps. Using the compact subgroup containing $w$,
closedness of the source Levi and the limit-of-compact-subgroups condition
on the target radical, it gives

$$
r(z) R(z)=\mathrm{induce}(r(z)J(z))=r(z)\,\mathrm{induce}(J(z)),
$$

where the last equality is `Refinement.induce_smul`. Evaluate on a section
$f$ at $x$, cancel the scalar in the common representation space $V$ and use
[`Refinement.induce_eval`](InducedStep.md). This gives the identity `hnear`

$$
(R(z)f)(x) = \bigl(J(z)(\mathrm{slice}_x f)\bigr)(1).
$$

## Passing to zero

For a section $f_0$ at zero, `regular` supplies sections $f_z$ specializing
to $f_0$. Fix $x$ and apply any algebraic linear functional $\ell$ on $V$
to both sides of `hnear` with $f=f_z$. The resulting functions $a,b$ are
meromorphic on the preconnected set $\Omega$ containing $s$ and $0$, and
both are continuous at zero.

`eq_at_of_meromorphicOn_of_eventuallyEq` propagates their equality. The
difference $a-b$ vanishes on a punctured neighbourhood of $s$, so its
meromorphic order there is $\top$. By
`MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected` the order is
also $\top$ at zero. Hence the difference vanishes near zero off the centre.
Continuity and uniqueness of the limit along the punctured neighbourhood
then give $a(0)=b(0)$.

`eq_of_forall_dual_eq` applies `Module.forall_dual_apply_eq_zero_iff` to
the difference of the two vectors. This removes $\ell$ and proves equality
of the values at every $x$. By `induce_eval` and extensionality the two
intertwining maps agree.

## Scope

The operator comparison is the step inside a common outer Levi used for
Kaletha–Mínguez–Shin–White, §2.7, Lemma 2.7.2 (`kmsw-1409-3731`, `chap2.tex`,
`lem:lirdesc2`, lines 522–525 and 746–753). There the outer Weyl action is
trivial. In the permutation case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
proof of Lemma 6.2.1 (`agikms-2410-13504-v3`, `2410.13504.tex`, lines
7632–7645), one also needs the action on the GL factor and the extension
at zero. Those are separate from the comparison proved here.
