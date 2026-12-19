# Extending local pairs on their own carriers

`realizes_parameter` constructs an action of $W_F\times\mathrm{SL}_2(\mathbb C)$
on the vector space of each native Frobenius-semisimple pair. This is a derived
consequence of `WeilDeligneRepresentation.Blocks.parameterNormalForm`, the
local irreducible reduction used in `Weil.Local.BlockSumParameter`, and the
calculation in `SpecialDeligne`.

`Realizes` requires semisimplicity at every $(w,1)$, recovery of the pair's
Weil action on the geometric graph, and regularity and the specified upper-root
derivative for every scalar coefficient of the Deligne action. Continuity of
the Weil restriction is handled separately in `LocalWDSurjection`.

* For a block $A\otimes\operatorname{Sp}(n)$, pull $A$ back by the Weil
  projection and tensor with `specialLift`. On the Weil factor the second
  operator is a scalar, and semisimplicity follows from semisimplicity on $A$
  and the tensor product lemma over $\mathbb C$. The graph identity follows
  from `specialLift_graph`. On a pure tensor $x\otimes y$, apply
  `specialAction_coeff` to the functional $y'\mapsto l(x\otimes y')$.
  The tensor product monodromy acts by $1\otimes N$ since the first factor
  has zero monodromy. Additivity gives the result on arbitrary tensors.
* On finite direct sums the operator and monodromy are componentwise.
  Semisimplicity follows from `isSemisimple_lmap`. For coefficients use
  induction on the direct sum, composing the functional with each inclusion.
* An equivalence of pairs transports the action by conjugation. Commutation
  with both the Weil operator and monodromy transfers the two identities.

Apply the normal form theorem using surjectivity of the degree, compatibility
of the norm and compactness of inertia for the actual local group. Each
irreducible factor has open inertia kernel, hence is continuous and acts
semisimply at every Weil element. The three steps above then supply the lift,
with no choice of coordinates or change of carrier universe.
