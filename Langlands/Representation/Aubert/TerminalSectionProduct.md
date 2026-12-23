# Products of induction–Jacquet section models

`Langlands.Aubert.SectionModel.coinvariantsEquiv` identifies ordinary
coinvariants of an external tensor by $U\times N$ with the tensor of the two
coinvariant spaces. The projection to the latter descends because the action
of each component disappears in its own quotient. Conversely, the map sending
$(v,w)$ to the class of $v\otimes w$ is invariant under $(u,1)$ and $(1,n)$.
Two applications of `Jacquet.lift` therefore give a bilinear map out of the
separate quotients. The linear maps are inverse by evaluation on pure tensors
of representatives and tensor induction.

`SectionModel.prod` constructs a section model for the external tensor of the
two term representations, assuming nonarchimedean groups with weakly locally
compact underlying spaces and compact left quotients by the two inducing
subgroups. It combines the coinvariant calculation with the binary induction
equivalence `Induction.BinaryTensor.equiv`. The coefficient action follows
by tensor induction from the two given covariance identities. The formulas
`prod_proj` and `prod_eval` express the projection and evaluation on pure
tensors as tensors of the respective maps.
