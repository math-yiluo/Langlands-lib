# Proof of the finite singleton reduction

`Langlands.Endoscopy.Generic.singleton` proves `SingletonStatement`.
It follows the singleton step of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
Corollary D.1.3, using the comparison in Varma, equation (6.1).

Apply `Classification.temperedUnitarityAndGenericity` over the canonical
local field to obtain a nonzero standard Whittaker functional $\Omega$ on
the GL representation. The pinned twist acts by `upperTwist` on the upper
unipotent subgroup. By `upperTwist_sum` and invariance of the additive
character, the standard Whittaker character is unchanged. Whittaker
multiplicity one gives the line spanned by $\Omega$.

The auxiliary lemma `unitAction` pulls $\Omega$ back along the involutive
intertwiner. The intertwining equation and character invariance put the
pullback on the same line, so it equals $s\Omega$. Evaluating twice on a
vector where $\Omega$ is nonzero gives $s^2=1$. Both signs have absolute
value one, and scalar multiples of $\Omega$ transform by the same scalar.
The twisted coefficient hypothesis therefore gives norm $d$.

Use the single occurrence $i$ as the unique index, reducing the packet sum
to $T_i$. Apply `principalRegular` with its expansion and the twisted one.
The ordinary coefficient at the specified orbit has norm one. The indicator
identity then forces the Whittaker space to be nontrivial. Uniqueness is
immediate from the cardinality. Finally a preimage of the trivial character
under the surjective pairing must equal $i$, proving the character identity.
