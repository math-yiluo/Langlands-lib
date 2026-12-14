# Finite scalar tests for a tame lift

Fix a KP trace cover of degree $n$ and rank $r+1$ with $r>0$, a tame
place $v$, and a comparison of the two completions. Use the normalized
integral splitting at $v$ and a Haar measure on the twisted cover.
For a cuspidal isomorphism class $A$, `tameLiftScalars` evaluates
`kpLinearLiftCharacter` of $A$ on the $r+2$ standard power tests attached
to a nonzero field element. This distribution uses a local lift witness
when one exists and is zero otherwise.

Under `KPMezoAssumptionOne`, `hasTameLiftParameter_iff_scalars` gives
the following equivalence for a realization $S$ of $A$ and a tuple $u$
of unordered nonzero eigenvalues. The relation `HasTameLiftParameter`
holds for $S,u$ precisely when each standard Hecke scalar of $u$ equals
the corresponding value of `tameLiftScalars` for $A$.

For the forward implication, good regular support (`kpGoodRegularSupport`)
allows `kpLinearLiftCharacter_eq` to identify the chosen distribution
with the distribution of the given witness. The corner character on its
fixed line gives the required values by `kpCoverStandardParameter_spec`.

Conversely, the last standard scalar is nonzero. The distribution must
therefore have a lift witness. The corresponding representation of the
cover has a nonzero integral fixed space, since otherwise the distribution
would vanish on the entire corner by
`Character.distribution_cornerTestFunction_of_finrank_eq_zero`.
The diagonal cocycle law and `kpTameSphericalFixedLine` give dimension
one. The linear component transfers across equality of cuspidal classes.
The standard scalars determine $u$, which proves that this witness has
the required parameter.

It follows that any two parameters arising from the same cuspidal class
agree (`tameLiftParameter_unique`). Finally `tameTraceWeight_parameters`
uses uniformizers with `HasKPStandardGenerators` outside a finite test set.
It **assumes** the standard Hecke scalars of each designated cuspidal
system there agree with `tameLiftScalars`. For each nonzero genuine
level-fixed compression trace, `tameTraceWeight_lift_iff` reduces the
simultaneous lift relation to these local parameter conditions. Existence
at the prescribed parameters and uniqueness then identify the fibre with
equality of the parameter functions. The comparison of the two sets of
scalar values for the prescribed systems remains a separate input.
