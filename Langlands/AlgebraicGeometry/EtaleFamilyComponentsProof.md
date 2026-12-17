# Recognizing the component sheaf by its geometric values

`Langlands.AlgebraicGeometry.etaleFamilyComponents` proves the general
criterion [EtaleFamilyComponentsStatement](EtaleFamilyComponents.md)
motivated by Ngô §5.5. Write $Q$ for `EtaleRelationQuotient.sheaf N`.
The proof identifies both sections of $Q$ and locally realized assignments
by comparing them on pointed étale neighbourhoods with constant labels.

## Comparing the two presentations

Fix a geometric point $p$ over $x$. On the identity test of $X$, the
[quotient theorem](EtaleRelationQuotientProof.md) `etaleRelationQuotient`
gives a surjective germ map $M\to Q_p$ with kernel $N(x)$, using
`OpenRelations N`. By hypothesis $q_p\colon M\to A_p$ is surjective with
the same kernel. In `equiv_of_ker` the first isomorphism theorem for both
maps gives an additive equivalence $e_p\colon Q_p\simeq A_p$ taking the
germ of $m$ to $q_p(m)$.

The projected section of $m$ restricts to the projected section of $m$
by naturality of the sheafification unit and projection (`projected_map`).
Every lift of $p$ to a test $U$ maps to the canonical lift on the identity
test. Compatibility of germs with restriction now proves `germ_eq_base`.
Thus `stalk_equiv` uses the same $e_p$ for every test and lift. In
particular, the whole assignment `label q U m` lies in the image of
`values e U`.

## Detecting and gluing sections

For any sheaf of abelian groups with such stalk identifications, `values_map`
expresses compatibility of `values` with restriction. To use the sheaf
condition, choose a pointed neighbourhood for each pair $(p,t)$ of a
geometric point and a lift to $U$. These neighbourhoods cover $U$.
Indeed, each $x\in U$ is the image of the geometric point obtained from
an algebraic closure of its residue field. Composing this point with
$U\to X$ gives $p$, and the point itself supplies $t$. Its chosen
neighbourhood therefore hits $x$. The criterion
`Scheme.ofArrows_mem_smallEtaleTopology_iff` and the sheaf condition
after forgetting to sets give `sheafFor_lifts`.

If two sections have equal values, their germs agree at every lift by
injectivity of $e_p$. The filtered colimit criterion `toPresheafFiber_eq_iff'`
gives a pointed neighbourhood of each lift where the two restrictions
coincide. Separatedness for this cover proves `values_injective`.

Conversely, suppose an assignment comes locally from sections. Choose one
such section on a pointed neighbourhood of each lift. Pulling any two
of them back along maps with equal composites to $U$ gives the same
values, hence the same section by injectivity. The sheaf condition glues
them. Evaluating the glued section at each lift via its chosen neighbourhood
recovers the prescribed value (`glue_values`).

## Equality of the two sets of assignments

* Given a section and a lift $(p,t)$, choose $m$ mapping under $q_p$ to the
  value there. The section and the projected section of $m$ have equal germs.
  As in the injectivity argument they agree on a pointed neighbourhood.
  On that neighbourhood the label is locally realized by hypothesis.
  Composing the neighbourhood maps proves `section_locally`.
* Given a locally realized assignment, pass first to a pointed neighbourhood
  where a family gives it. Choose a label $m$ matching its value at the
  lift and refine again so a family realizes this label. Stability keeps
  the first assignment in the family set after restriction. By `OpenEquality`
  there is an open containing the chosen point on which both families have
  the same values at **every** geometric lift. The spectrum of the field
  has one point, so the lift factors through this open (`near_of_equal`).
  There the assignment is the label of $m$, hence comes from a section
  (`family_near`). Applying `glue_values` finishes the reverse inclusion.
