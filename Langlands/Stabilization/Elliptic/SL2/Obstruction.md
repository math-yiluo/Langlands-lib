# The obstruction character of a regular elliptic element in SL₂

Let $F$ be a number field and $E=F[\eta]/(\eta^2-d)$ with $d$ a
nonsquare. Fix $z=a+b\eta$ of norm one with $b\ne0$. The reference
element is the matrix of multiplication by $z$ in the ordered basis
$(1,\eta)$. For any [torus model](Realization.md) `m`,
`m.datum z` takes the split group as its own quasi-split form, the
identity inner twisting and the identity derived cover. The section
`m.point z` supplies the reference element.

`ObstructionStatement` uses the explicit input
[`GlobalTorusTateNakayamaStatement`](../AdelicTorusDuality.md). It
asserts the existence of both the model and the [determinant
labelling](Determinant.md). For **every** such pair of choices the
datum is regular elliptic and its geometric class is `geometric z`.
The map `relabel` transports the adelic fibre along that equality.

The group $\mathfrak K$ of the datum has two elements. For every
adelic class $A$ in this geometric class there is a unique character
$\chi_A$ satisfying [`RegularDatum.HasObstruction`](../GlobalObstruction.md),
and every character occurs. This graph uses the first cohomology
class of the torus torsor and its adelic Tate–Nakayama values, as in
Kottwitz (1986), §§6.1–6.6, pp. 381–383. For the unique
$\kappa\ne1$ it gives
$$
\chi_A(\kappa)=\epsilon_{E/F}([\det g]),
\qquad \delta=g\,\mathrm{embed}(z)\,g^{-1}
$$
where $\delta$ represents $A$ and $\epsilon_{E/F}$ is the quadratic
Artin sign on the idèles modulo norms. The formula uses the
determinant label, so it holds for every transporter $g$. The
character is trivial exactly when $A$ has a unique rational lift.

This comparison specializes (9.6.4) of Kottwitz, pp. 394–395, to
the two characters in the average following (5.8) of
Labesse–Langlands (1979), pp. 755–756. The [fixed point
calculation](Dual.md) gives a group of order two. Hence the value
at its generator is a sign and is $1$ precisely for the trivial
character. The rational image criterion for the obstruction and the
determinant test give the same locus for the value $1$, since
localization on rational classes is injective here. This determines
the value also on the complement. The reference class and a class of
negative Artin sign account for the two characters. In particular,
inverting the transporter as in the opposite conjugation convention
does not change the sign.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §5, pp. 755–756, (5.7)–(5.8) and the following character average.
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §§6.1–6.6, pp. 381–383, and §9.6, pp. 394–395, (9.6.4).
