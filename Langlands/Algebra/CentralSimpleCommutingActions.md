# Commuting actions of a central simple algebra and an extension field

Suppose a field $F$ over $K$ and a $K$-algebra $A$ act by commuting ring maps in a rational algebra $B$, and the maps agree on $K$. Assume $F$ is a rational algebra as well. `jointAction` constructs a rational algebra map from $F\otimes_K A$ to $B$ whose value on pure tensors is the product of the two actions.

The common image of $K$ may fail to be central in all of $B$. Its centralizer contains both actions and carries a $K$-algebra structure. The tensor product universal property there gives the desired map after inclusion in $B$.

When $A$ is finite-dimensional central simple over $K$, the tensor product is simple by `isSimpleRing_baseChange`, hence its map to any nontrivial target is injective. For $F$ finite over the rationals, `joint_semisimple` also shows that this algebra remains semisimple after any rational scalar extension to a field. Its centre is a finite extension of the rationals and therefore étale, so `semisimpleScalarExtension` applies.
