# The central projector for a tensoring image

The projection in Knapp's tensoring construction (1986, §X.9, Proposition 10.44) acts here on the Harish-Chandra space of the Hilbert tensor. The tensoring image embeds in that space and its range equals the range of an element of the enveloping center acting idempotently. The central element evaluates to one at the target infinitesimal character and to zero at each distinct comparison character in a given finite family.

`nonempty_tensoringCharacterProjector_of_moduleFinite` starts with an admissible representation of a connected group and a Harish-Chandra module finitely generated over the enveloping algebra. The finite-dimensional center image on the tensor gives the idempotent, and `tensorHarishChandraEquiv` carries the algebraic tensor's primary subspace to the primary subspace of the Hilbert tensor's Harish-Chandra module. The image is admissible by the injective compact intertwiner and the admissibility criterion from its Harish-Chandra module.

For a connected group with compact Cartan, the discrete-series action is unitary on the full group. Irreducibility gives the admissibility and finite generation required by the general construction.
