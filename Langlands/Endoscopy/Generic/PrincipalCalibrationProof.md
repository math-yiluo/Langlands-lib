# Total Whittaker multiplicity from the principal data

The module proves `principalCalibration : PrincipalCalibrationStatement`
by cases on the two constructors of `PrincipalCalibration`.

## The trivial group

The private lemma `trivialLine` treats an irreducible representation of a
group with a single element. Irreducibility makes the space nonzero. Every
linear form is then a Whittaker form, since the subgroup acts trivially and
the character takes the value one at the identity; so the space of
Whittaker forms is the whole dual, which is nonzero. Given a nonzero form
$\Omega$, choose $v$ with $\Omega(v)\ne 0$. The line spanned by $v$ is
invariant, hence equals the whole space by irreducibility, and every form
$\ell$ equals $(\ell(v)/\Omega(v))\,\Omega$.

In the `trivial` case each member of the packet is irreducible, so
`trivialLine` gives proportionality for every member. Since the packet has
exactly one index, that index is the unique one with nonzero Whittaker
forms.

## The general linear case

In the `gl` case the proof applies `tableMultiplicity` to the data of the
constructor, with the table hypotheses `Presents`, temperedness and ECR1,
and the regular index `j₀` with its `WhittakerLattices` condition. Its
first conclusion `GermModel.AtOrbit` contains, as its last component,
proportionality of the Whittaker forms of every member; its last conclusion
is the unique member with nonzero Whittaker forms. Together they give
`UnitMultiplicity w'.U w'.χ X.Q.π`.
