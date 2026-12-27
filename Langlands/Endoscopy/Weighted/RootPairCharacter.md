# The ordinary character on multiples of a coroot

For an ordinary chart $A$ of a local family, `A.corootClass i m` is the
image of $m\alpha_i^\vee$ in the Galois coinvariants of the centralizer
cocharacter lattice, using the chart identification. Here $m$ is any
integer. If `A.index c` equals that image and `A.Evaluates w χ`, then
`Evaluates.of_corootClass` gives $w(c)=\chi(m\alpha_i^\vee)$ by
`classWeight_of_lift` applied to the inverse fixed dual point.

Take an induction $E$ from $S$ inside $M$, a map of the local finite group
into the acting group, and a representative $Z$ of a regular parameter
on $S$. In a chart over $Z$ for the projected parameter, assume the same
equality of the class index with `A.corootClass i m`.
`RootInduction.local_character_coroot` evaluates the weight selected by
`local_character` as
$$
  \bigl(\kappa(\alpha_i^\vee)^{-1}\bigr)^m.
$$
For $i\in S$ this gives one by the definition of the inducing subsystem
(`local_character_internal`).

Suppose instead $i\notin S$, the only positive-order pair in $M$ is
$\pm\alpha_i$ with the remaining root values units, and the base element
in `ToralPoint.RootSquare` is a nonsquare. Then the weight is $(-1)^m$
by `local_character_nonsquare`. Indeed some Galois element moves the root
value. Correct its datum action by the Weyl group of $S$. The correction
also works in $M$ for the inducing action, which preserves $M$. By
`GaloisCorrection.index_pair` it must send $i$ to its opposite.
`kappa_correction` lifts the correcting Weyl factor by `InducedCharacterProof`
to an automorphism fixing $\kappa$. Its composite with the inducing action
fixes $\kappa$ and has the same root permutation as the correction.
Consequently $\kappa(\alpha_i^\vee)$ equals its inverse. Since $i\in M$
and $i\notin S$, this forces $-1$ (`kappa_of_nonsquare`).

These calculations apply to weights in the base cases of Halleck-Dubé,
Lemmas 16.20–16.21, (16.4.1) and (16.4.3), pp. 158–160, via the locations
of the pairs in `SimpleRootPair`. The class index hypothesis is explicit.
There is no claim here about which classes contain integral elements or
their masses.
