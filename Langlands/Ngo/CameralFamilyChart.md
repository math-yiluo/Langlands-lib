# Families in one frame

`Langlands.Ngo.Cameral.FamilyChart.existsUnique` is a change of coordinates
for the equivariant families in `CameralTwistedFixed`. Fix a test scheme
$T$ over $S$, a parameter $c$ in the twisted quotient and a section $s$ of
the auxiliary torsor $Q$ over $T$. The group of $Q$ acts on the character
lattice through the given change of group and root datum action.

`Data` specifies a torus value for every $g:U\to T$ and every lift of the
parameter in the section $g^*s$. It satisfies naturality under further
restriction and the Weyl transformation law on characters. Every such datum
extends to exactly one family on all frames with the full semidirect product
transformation law. `read` restricts an existing family to this datum.

For existence, transport the Cartan lift through the twisted space to put it
in the section $g^*s$. Read its torus value there. To return to the original
section, use the two charts of the twist of the diagonalizable group
provided by `TwistedGroup.exists_of_descent`. Both chart changes commute with
restriction. For a constant change from $g^*s$, the two chart transformation
laws and the Weyl condition give the required character formula. For a
variable section, its ratio to $g^*s$ is locally constant. Restricting to its
open fibers reduces the formula to constant changes. Equality there implies
equality of the units by the sheaf property of regular functions. The same
argument forces uniqueness.

This is an internal descent lemma for the family description of the twisted
fixed group. Its motivation is the diagonal action in Ngô, *Le lemme
fondamental pour les algèbres de Lie* (2010), §2.4.4. The proof here uses
arbitrary discrete torsor groups and makes no affineness assumption on $T$.
