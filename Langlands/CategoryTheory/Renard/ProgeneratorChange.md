# Changing the object of a module-valued Hom functor

For isomorphic objects \(P,Q\) of a preadditive category,
`endRingEquivOfIso` equips conjugation with its additive law. Writing
\(e:P\cong Q\), the endomorphism \(a\) goes to \(e a e^{-1}\).

`coyonedaChangeIso` identifies \(\operatorname{Hom}(Q,-)\), with
scalars restricted along this conjugation, with
\(\operatorname{Hom}(P,-)\). Its component is precomposition with \(e\);
the inverse precomposes with \(e^{-1}\). The conjugation formula makes
this map linear over \(\operatorname{End}(P)^{\mathrm{op}}\), and
associativity gives naturality. Restriction along a ring isomorphism is
an equivalence, so `isEquivalence_coyoneda_of_iso` transfers the
Hom-equivalence property across the object isomorphism.

This is a categorical comparison for the choices of induced object in
Renard's (VI.10.4.2). It permits replacement of an induced
progenerator by an isomorphic model in the same actual block; it does
not prove the progenerator or Hom-equivalence hypotheses.

Source context: David Renard, *Représentations des groupes réductifs
p-adiques*, French edition dated 9 July 2026, VI.10.4, printed
pp. 209–210 / PDF pp. 215–216. Registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
