# Selection by the character of an endoscopic datum

`sharpEndoscopic` proves `SharpEndoscopicStatement` for one datum and a
linear functional \(L\) satisfying `EndoscopicCharacter.FactorsThrough`.
The sum and the change of level give the individual terms in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.8.1(8) and (7), pp. 1242–1243. Write \(\alpha\) for the
character of the datum and \(r\) for its ramification set.

If \(r\not\subseteq V\), `vanishes` enlarges \(V\) to \(V\cup r\).
At a place in \(r\setminus V\) the inserted unit has zero transfer by
`EndoscopicCharacter.ramified`, since \(V\) contains the ambient
ramification set. The kernel condition gives zero, and `refine_level`
identifies this tensor with the original one. The same argument applies
to any projected tensor at \(V\).

Suppose \(r\subseteq V\). Replacing one factor by another with the same
transfer at the given index leaves the value unchanged. Indeed, `update`
applies the kernel condition to the difference and uses multilinearity.
Finite induction in `congr` then permits simultaneous replacement of all
factors. For local conjugation by \(a\) at \(u\), equivariance and
`transfer_act` allow replacement of the conjugated factor by
\(\alpha_u(a)^{-1} f_u\). Pulling out the scalar proves `covariance`.
When \(r\not\subseteq V\), both values in the covariance formula vanish.

`GlobalAction.raiseLevel` regards a character at a smaller level as one
at a larger level. Its underlying homomorphism is unchanged, since the
outside subgroup for the larger level is contained in the old one.
For \(r\subseteq V\) this puts \(\alpha\) in \(\mathcal C(V)\).
By `transfer_project`, projection with \(\chi\) leaves each transfer
unchanged when \(\alpha=\chi\). For distinct characters `locals_injective`
at the large level \(V\) gives a place where their components differ.
The projected transfer there is zero. Thus `select` gives the unprojected
value for \(\alpha=\chi\) and zero otherwise. In `decompose` the sum
reduces to this single term if \(r\subseteq V\), and every term vanishes
otherwise.

Finally, `insert_units` applies `select` at both \(V\) and \(U\), using
`large_mono` and raising \(\chi\) to \(U\). The equality of global
characters is the same condition at either level, and `refine_level`
identifies the unprojected tensors. This also covers a datum whose
ramification first becomes fully displayed at \(U\).
