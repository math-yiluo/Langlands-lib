# Induction for a family closed under endoscopic splitting

`Langlands.Endoscopy.Generic.classicalInduction` proves
[`ClassicalInductionStatement`](ClassicalInduction.md) at its full universe
parameters. This is the nonarchimedean induction of Corollary D.1.3 of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 180–181,
conditional on the local comparison data. The proof combines two theorems of
the Library: `smoothConjecture_of_principal`, which proves
[`SingletonApplicationStatement`](SingletonApplication.md) and handles
singleton packets with a principal comparison, and `classicalStep`, which
proves [`ClassicalStepStatement`](ClassicalStep.md) and handles larger
packets.

**Induction.** The argument uses strong induction on the standard dimension
`C.dimension P.blocks` of the parameter, generalizing the parameter at each
stage. Fix a tempered parameter $P$, a member $X$ of the family at $P$ and a
Whittaker datum $w$. The packet index type is nonempty, so its cardinality is
either one or greater than one.

**Singleton packet on a trivial group.** The private lemma `trivialGroup`
treats the first alternative of the singleton hypothesis. When the group is
trivial, every linear form is equivariant for the trivial unipotent group, so
the space of Whittaker functionals of the sole member is the entire dual.
Irreducibility makes the representation space nonzero, so its dual is nonzero
and the member is generic. Surjectivity of the connected character labels
(`X.onto`) places the trivial additive character on the sole index, and the
trace compatibility `X.trace`, transported along the equivalence `X.equiv`
with the component group, shows that the pairing is identically one.

**Singleton packet with a principal comparison.** In the second alternative
the hypothesis supplies a principal comparison $L$, the data of
`ClassicalPacket.PrincipalInput` and ECR1 for the full packet. Every block of
a tempered parameter has Arthur dimension one, hence the distinguished Arthur
element `P.sArthur` vanishes. The packet relabelled at $w$
(`X.Q.relabel w (X.d w)`), the full packet `X.full w`, the connected labels
`X.labels w` with their presentation and pairing, the surjectivity
`X.onto w`, the trace compatibility `X.trace w` and the unpacked principal
input are exactly the hypotheses of `smoothConjecture_of_principal`, whose
conclusion is genericity at $w$.

**Larger packet.** Apply `classicalStep` to $X$ at $w$. For each connected
sign with nonzero full class it requires a split, a normalized comparison, the
tensor character identities, and genericity of the two factor packets at all
Whittaker data whenever the factor has strictly smaller standard dimension and
tempered blocks. The family hypothesis for larger packets supplies the split
$D$, the comparison and the tensor relations, together with the membership of
both factors `D.pos` and `D.neg` in the family at their parameters. Under the
strict inequality and temperedness, the strong induction hypothesis at the
smaller dimension then gives genericity of each factor, simultaneously for all
Whittaker data on that factor.
