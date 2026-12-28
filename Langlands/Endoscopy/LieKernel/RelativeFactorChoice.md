# The splitting term of an ordinary Lie algebra diagram

Fix an ordinary diagram $d$ and the local field and splitting data of
`OrdinaryContext.FactorChoice`. Two choices $c,c'$ on this diagram give the
same character $s_T$ and, for connected reductive $S$, the same factor
$\Delta_I$. These are consequences of the pinned transport in
`LieTrace.OrdinaryGeometry` and the splitting class comparison for
Langlands–Shelstad, *On the definition of transfer factors*, §§2.3 and 3.2.
They do not compare distinct diagrams.

For a diagram admitting a choice, `Diagram.splittingData` selects the pair
$(s_T,\Delta_I)$ from one such choice. `FactorChoice.splittingData_eq`
identifies this pair with the one computed from any specified choice when
$S$ is connected reductive, by the two uniqueness arguments below.

* `FactorChoice.transport_eq` starts with a conjugating isomorphism $e_0$
witnessing the transport of $s_T$ to $s$. For another such isomorphism $e$,
the difference between the action of $e_0^{-1}e$ on each cocharacter and
the identity lies in the span of the endoscopic coroots, by
`sub_mem_corootSpan_of_isConjugatingIso`. The pullback of $s_T$ along
$a e_0$ kills that span by `apply_corootSpan_eq_one`. Thus $a e$ gives the
same pullback.
* `FactorChoice.sT_eq` uses one $e$ for both choices. Injectivity of the
pinned dual embedding gives equality of their pullbacks. Every cocharacter
of the target comes from one of the pinned torus via $a e$, as seen by
composing with the two inverse isomorphisms.
* `FactorChoice.I_eq` uses the equality of the two characters. Although the
$a$-data are functions defined on the entire character lattice, their values
on the roots are prescribed by the differential at the Lie coordinate. The
second splitting witness therefore works for the first function as well,
with the same transported data on the simply connected cover, class and
pairing. After base change to the separable closure, `rootDatumExistence`
supplies the root datum of the maximal torus.
`IsDeltaIValue.unique_of_rootDatum` then compares the two splitting values.
