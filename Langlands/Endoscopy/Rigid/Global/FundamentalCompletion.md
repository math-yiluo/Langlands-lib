# Completion of a presentation of the algebraic fundamental group

The localization in Kaletha, *Global rigid inner forms and multiplicities
of discrete automorphic representations*, §3.8, pp. 57–58, uses geometric
cocharacters modulo the image from the simply connected cover. This
module compares these quotients for a fixed presentation over the number
field and its base change to the completion.

`completedChoice` pulls back the maximal torus, the derived subgroup
and its simply connected cover. Maximality and the covering property
persist by field extension. `completedChoice_scIso` compares the two
preimage tori in the simply connected groups. It uses preservation of
the pullback defining the subgroup intersection, with compatibility
of the second projection to the maximal torus.

By naturality of `completionLattice`, the comparison on cocharacters
carries the image of the simply connected torus onto the corresponding
image over the completion. `completionAtChoice` is the resulting linear
equivalence of quotients. `completionAtChoice_projection` computes it
on a cocharacter, and `completionAtChoice_action` proves compatibility
with restriction along the decomposition homomorphism by lifting a class
to a cocharacter and applying `completionLattice_action`.
