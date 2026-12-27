# Orbital matching for the residual of a compound character

Arthur, *A stable trace formula I*, §1, pp. 17–19 and 21,
(1.4) and (1.6), describes the orbital normalizations underlying
the stable sums. The spectral versions of §6, pp. 83–84,
(6.2)–(6.3), appear on pp. 88–89 with Local Theorem 2′.
This module gives an orbital criterion for the stability of
the subtraction, using the semi-global terms of
Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.4.7–X.4.8, pp. 1198–1200.

`CompoundTerm` chooses a component of an ordinary site, one of
its represented Levi subgroups \(M\), and `CharacterData` at
the component level. It carries the comparison and partial limits
of `CompoundDescent` and `CompoundResidual`, with unitary centre
and zero in the closure of the regular parameter set. Its test map
uses the site's `InvariantTuple.test` and the identification of
the top Levi. By `form_apply` the form on the whole tuple is
\[
  \sum_{\pi}\Delta(\pi) I_M(\pi,f_i)
    - \mathrm{proper}(\mathrm{test}(f)).
\]
The first term is the finite row of actual `invariantCharacter`
values for these operators and the component test \(f_i\).
The second uses the selected translates and their prescribed
limits. If the selected set is full, `off` gives the zero form.

For a remaining translate, `OrbitalMatch` assumes determination
of the target quotient by its selected regular evaluations. On a
spanning family of level tests it requires a representative of
the corresponding source class on which each matching row is
a fixed finite linear combination of the original regular stable
orbital sums. The coefficients may depend on the row and include
the measure normalizations. They are independent of the test.

`OrbitalMatch.evaluation` applies the transfer identity to those
representatives and extends the equality of linear maps from
the spanning family. Assume the geometric stably null subspace
is the joint kernel of the regular stable orbital sums. All the
selected evaluations then vanish on an unstable projected test.
Determination gives zero transfer. Applying this to each remaining
translate proves `stable` by the residual kernel argument.
`descends` gives the unique linear form on the image of the
projected tests in the geometric stable quotient.

`principalRows` uses these two conclusions to construct
`Site.PrincipalRows` for supplied elliptic data, representatives
and weights. All translates must be selected off the principal
datum, and the remaining ones at the principal datum must satisfy
the orbital criterion. This construction leaves those assumptions,
the weighted limits, and the identification of the supplied rows
and operators with the intended spectral data open. It covers
component rows with finite unitary support.
