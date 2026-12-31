# Elliptic support and proper induction for almost compact classes

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
p. 29, defines cuspidality in the ordinary and stable almost compact
spaces by vanishing on properly induced arguments. In Proposition 3.1
descent gives vanishing on induced arguments on pp. 34 and 38.
Here is a criterion for the source spaces in (3.1) and (3.2) that
allows the descent calculation to use a chosen cover of the proper
Levis. The argument applies to the orbital class itself, without a
choice of basis of the geometric distributions.

`SourceCentre.ellipticSupport` consists of the classes whose evaluations
at nonelliptic regular points vanish. This condition concerns values at
regular points only. `ellipticSupport_le_cuspidal` follows because the
defining cocharacter of a proper Levi witnesses nonellipticity at every
point in its image.

Conversely, suppose `D` is a `SourceSpace.LeviCover`. Its completeness
condition concerns noncentral cocharacters fixed by a twisted adjoint
action, up to rational conjugacy. `LeviCover.meets`, applied with
`leviSemisimpleDescent`, moves any nonelliptic regular point by rational
conjugacy to the regular image of one of the Levis in `D`. Vanishing
on that image holds on every height component by `mem_iff_slices`.
Apply this to the component indexed by the height of the original point.
If vanishing of a row is preserved by rational conjugacy, this proves
`cuspidal_eq_ellipticSupport`.

* `ordinary_cuspidal_eq` uses coherent measures and the discriminant
  conjugacy law in `RowLaws`. The factor in `Source.eval_conj` is a unit,
  so it preserves vanishing.
* `stable_cuspidal_eq` uses the invariance of the orbit parameter and
  its classification of semisimple geometric classes. For
  `stable_row_geometric`, a transversal of rational orbits for one
  point is also a transversal for the other. On a compact representative
  of a test class the sums are equal by `StableLocalization.same_sum`.

Finally `ellipticSupport_inducedCharacter` applies the forward inclusion
to a singleton family containing any proper Levi \(R\) of \(M\).
With compatible evaluations and parameters, compatible central data
and a surjective lift of the centre, `cuspidal_iff_inducedCharacter`
gives vanishing on the induction of every geometric character argument
of \(R\), including singular arguments. Thus the two equalities above
allow one to test descent on a complete cover and then use an inducing
Levi outside that cover.
