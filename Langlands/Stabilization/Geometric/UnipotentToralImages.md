# Identity classes and geometric transfer of semisimple parts

This internal criterion isolates a consequence of the semisimple matching
used for the auxiliary images in Arthur, *A stable trace formula I*, §§4–5
and §7. It concerns only the support of a transfer. The argument needs
neither the value of the transfer factor nor a choice of a maximal torus
over the local ground field.

Let $K$ be a completion. For a rational representative $x$ in a component
with induced central torus $Z$, `Descent.RepresentsOnTorus` takes a central
quotient by $Z$, a maximal torus embedding over $\overline K$, and an
element $t$ of that torus. It requires that the projected $x$ become
conjugate to the image of $t$. The lemma `RepresentsOnTorus.mem_range_iff`
proves
$$ x\in\operatorname{im}(Z(K))\quad\Longleftrightarrow\quad t=1. $$
Indeed the kernel of the quotient on rational points is the indicated
image. Conjugacy to the identity forces equality. In one direction the
closed embedding of the torus cancels, and in the other the extension
of scalars on the affine quotient is injective.

`AuxiliaryTransfer.ToralImages` requires that for each stable auxiliary
index with an image, the two semisimple parts have representatives
matching this way at every place of the set. The two embeddings at one
place share the same torus and the same $t$. This is a condition on the
support of the actual image map. It does not characterize endoscopic
matching or imply that the embeddings are admissible.

`ToralImages.preservesIdentity` evaluates each part at the chosen class.
The identity criterion for a class in `Descent.UnipotentBlocks` reduces
the question to membership in the central image. Such membership is
componentwise because the local lifts assemble into a tuple. Applying the
local equivalence twice thus proves both implications of
`AuxiliaryTransfer.PreservesIdentity`.
