# Weil representatives and the induced character cocycle

Mœglin–Waldspurger I.2.2, p. 30, uses representatives $w_i$ satisfying
$w_i w=v_i(w)w_j$ with $v_i(w)$ in the subgroup of the root field.
Here the index is an embedding $i$, and $j$ in this relation is
`back p w i`, the image under the inverse action of $w$. A `Transversal`
chooses representatives relative to a fixed base embedding. The formula for
`step` solves the displayed relation for $v_i(w)$. The product law for
these subgroup elements gives the cocycle identity for `cochain`, whose
coordinate at $i$ is the subgroup character evaluated on $v_i(w)$.

For a finite extension, the action on an embedding is locally constant
by openness of the subgroup fixing the image field. If the Weil map is
continuous, so are the step maps and the resulting cocycle. On the
stabilizer of the base embedding the step is conjugation within the
stabilizer. Its character therefore gives the original character, proving
`value_cochain` on every Artin image for the given reciprocity homomorphism.

For symmetric roots `Signed` imposes $w_{-i}=w_0w_i$ at positive $i$,
with $w_0$ reversing the base embedding. A dense image in the Galois group
of a normal extension suffices to choose the representatives. Each open
fiber in the orbit of the base embedding meets the image, so one can
choose representatives for positive embeddings and a reversal, then
use the involution of the root field to fill the negative half.
