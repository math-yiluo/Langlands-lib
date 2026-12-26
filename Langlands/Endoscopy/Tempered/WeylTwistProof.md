# Twisting the normalized Weyl integral: proof

`Langlands.Endoscopy.Tempered.weylTwist` proves
[`WeylTwistStatement`](WeylTwistStatement.md) in all three universe parameters `g`, `v`
and `u`, for the type exactly as stated there. The sources and the meaning of the
hypotheses are on the statement page. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Step 1: the twisted equivalence

The relation \(\chi(p)e(\sigma(p)v)=\tau(p)e(v)\) is unchanged when both sides are
multiplied by the normalizing character \(\delta(p)\), so \(e\) is an equivalence from
the \(\chi|_P\)-twist of \(\delta\otimes\sigma\) to \(\delta\otimes\tau\). Since
\(\ker\chi\) is open, `smoothInductionTwistEquiv` moves the twist by \(\chi\) inside
smooth induction, and `smoothInducedEquiv` induces the equivalence \(e\). Their
composite is the asserted \(E\); by linearity of \(e\) it satisfies
\(Ef(g)=\chi(g)e(f(g))\). This is the private lemma `lift_twist`.

## Step 2: pulling back smooth dual vectors

Let \(\ell\) be a smooth dual vector of \(\tau\). The same relation makes \(e\) an
equivalence from the \(\chi|_P\)-twist of \(\sigma\) to \(\tau\), and
`contragredientMap` turns \(\ell\) into a smooth dual vector of that twist with linear
form \(\ell\circ e\). The kernel of \(\chi|_P\) is open in \(P\), so
`smoothContragredientTwistEquiv` identifies it with a smooth dual vector \(L\) of
\(\sigma\) with the same linear form, \(L(v)=\ell(e(v))\). This is the private lemma
`pull_dual`.

## Step 3: comparison on the chamber

Apply `Realizes` for \(A\) to \(f\), \(g\), \(L\), giving a function \(a\), and for
\(B\) to \(Ef\), \(g\), \(\ell\), giving a function \(b\). Put
\(s=\chi(w^{-1})\chi(g)\). For \(z\) in the chamber, let \(I\) and \(J\) be the
functions on the quotient supplied by the two realizations, with
\(a(z)=k(z)\int I\) and \(b(z)=k(z)\int J\). For \(n\in N'\) we have \(\chi(n)=1\)
because \(N'\subseteq\ker\chi\), hence \(\chi(w^{-1}ng)=s\), and by Steps 1 and 2
\[
 J([n])=d(z,w^{-1}ng)\,\chi(w^{-1}ng)\,\ell\bigl(e(f(w^{-1}ng))\bigr)=s\,I([n]).
\]
Every point of the quotient is a class \([n]\), so \(J=s\,I\), and
`MeasureTheory.integral_const_mul` gives \(b(z)=s\,a(z)\).

## Step 4: continuation to zero

The functions \(b\) and \(z\mapsto s\,a(z)\) are analytic on a neighborhood of each
point of the preconnected domain and agree on the chamber, a nonempty open subset of
it. The identity theorem `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` makes
them agree on the whole domain, in particular at \(0\). This is the private lemma
`continuation`. Hence
\[
 \ell\bigl(B(Ef)(g)\bigr)=b(0)=s\,a(0)=s\,L\bigl(Af(g)\bigr)
 =\ell\bigl(\chi(w^{-1})\chi(g)\,e(Af(g))\bigr).
\]

## Step 5: separation

As a closed subgroup of a locally compact group, \(P\) is locally compact, and it is
Hausdorff and totally disconnected. Since \(\tau\) is smooth,
`Langlands.Representation.eq_of_forall_smoothDual_apply_eq` shows that smooth dual
vectors separate the vectors of \(Z\). Step 4 holds for every \(\ell\), so
\(B(Ef)(g)=\chi(w^{-1})\chi(g)\,e(Af(g))\).
