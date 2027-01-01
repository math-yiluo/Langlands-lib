# Compact correction and stable interpolation with the full central character

This is a local construction for the auxiliary target of Arthur, *A stable
trace formula III*, §3, especially (3.2′) and the compact modification
around (3.9). It uses an auxiliary space $Y$, a target Levi embedding into
an ambient stable space, and a source test subspace $S$. The linear map $I$
sends stable orbital distributions to source distributions. Its desired
value at a test $f$ and a distribution $\delta$ is $I(\delta)(f)$.

## The bound on a section

`SectionBound` asks for a compact set of stable parameters containing the
nonzero supplementary values at common regular points of selected heights,
for each $f$. Suppose the relevant parameters instead come from points of
$ZK$, where $Z$ is the full inverse image of the given central subgroup
and $K$ is compact. `compact_parameters` and `sectionBound_of_support`
show this suffices. Only finitely many projected heights occur on $K$.
For each, choose one central translation taking it to the section. If
$ax$ with $a\in Z$, $x\in K$ already lies over the section, then its
projected height agrees with that of the chosen translate of $x$.
Cancelling the height of $x$ gives equality of the projected heights
of the multipliers. `compact_translates` moves $a$ by an auxiliary
kernel element into a compact set depending only on that height.
This preserves the stable parameter of $ax$. The parameter map is
continuous, so the image of the union of the finitely many compact
sets of multipliers times $K$ is a compact bound.

`sectionBound_of_recursion` applies this argument when the supplementary
row is the stable integral of the compact recursion. The weighted rows
must have `SupportedOnCompact` for supports upstairs with the indicated
stable parameter, under translation by $Z$. `CompactSystem.support` and
`StableSystem.stableSupport` propagate this through both subtractions.
A nonzero row then forces the support to meet $ZK$, giving the required
parameter. The initialization of the weighted rows and their support are
inputs.

## The two linear maps

`compact_correction` assumes local representatives as in `GermsOn`
with singular agreement and regular agreement on a specified set $\Omega$,
an admissible `StableCompactModification` with the specified regular row,
and the section bound. The common regular set must be closed under central
translation and the regular values of $I$ must have the inverse character.
The correction $\theta_M f$ must belong to the full almost compact image.
The two height charts satisfy `HeightComparison`, the character is locally
constant, and the full central height fibres are compact.

Apply `glue_on` only on the section to the sum of the regular
values of $I$ and the values of $\theta_M f$. The correction has the
required character by `equivariant`. Hence `realize_compact` gives an
orbital class with a compact representative modulo $Z$ agreeing with this
sum everywhere on the common regular set.

`exists_epsilon` assumes that $\Omega$ separates stable orbital classes.
This holds, for example, for a dense set of common matching rows.
The theorem obtains a linear map $e$ into the compact image by
`ext_of_separates`, since the prescribed sum is linear in $f$.
Define $\epsilon=e-\theta_M$ in the full almost compact image. On common
regular points $e$ has the supplementary values by `add_eval_θM`, and
$\epsilon$ has the desired values of $I$. `AuxiliaryHeight.extend_on`
then gives finite support of the slice evaluations and
$\sum_y \delta(\epsilon(f)_y)=I(\delta)(f)$ for every stable geometric
$\delta$. The construction does not assume comparison at the given Levi.
It leaves the verification of the germs and the other inputs for any
particular weighted integral separate.
