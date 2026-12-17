# Proof of multiplicity and separation for mixed residual induction

`Langlands.Endoscopy.CoTempered.mixedInduction` proves
[`MixedInductionStatement`](MixedInduction.md), with the local inputs of
`MixedInputs`. The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma 7.6.1 and proof, pp. 133–135,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Which residual classes can occur?

Let $z$ be a non-tempered class in the support of the residual packet $L$.
`MixedInputs.residual` evaluates `transfer` at $z$. Each term of the signed
correction vanishes there because its label has the tempered diagonal
parameter. The unsigned sum contributes a nonnegative integer per
occurrence and at least one $1$. Thus some $U_\sigma=\Delta\rtimes\sigma$
has nonzero composition multiplicity at $z$. If $z$ differed from its
Langlands quotient class, `other` would make $z$ tempered. So $z$ is the
class of that quotient. This calculation allows repetition in $L$ and does
not require positivity of the signed sum elsewhere.

## How a simple head controls a semisimple quotient

`SemisimpleQuotient.heads` treats arbitrary finite sums and smooth
representations in the indicated universes. Write the surjection as
$(f_{ji})$ from the sum of $U_i$ to the sum of irreducibles $V_j$.
Every nonzero $f_{ji}$ is onto by irreducibility. The lemma `entry` uses
`IsIrreducibleHead.headKernel_eq` to identify its kernel with the canonical
head kernel of $U_i$. The resulting equivalence from the canonical head to
$V_j$, compared with the equivalence to the specified head, identifies
$[V_j]$ with that head class.

Surjectivity and a nonzero vector supported at $j$ show that row $j$ has a
nonzero entry. Distinct head classes force every other entry of the row to
vanish. If $j\ne k$ have the same label, the unique nonzero entries in the
two rows must be in the same column $i$. Choose a preimage of a vector
nonzero at $j$ and zero elsewhere. Its $i$-th component belongs to the
kernel of $f_{ki}$ and lies outside the kernel of $f_{ji}$. Both kernels
are the canonical head kernel, a contradiction. This is where uniqueness
of the quotient kernel matters. Uniqueness of the isomorphism class alone
would allow two independent projections of a direct sum of two copies of a
simple module.

## Application and separation

`TemperedBounds.injective` passes absence of repetitions from a tempered
packet multiset to the list of summands using `one`, then deduces
injectivity on the whole finite index type. `TemperedBounds.separate`
applies `two` for distinct members of one inducing packet. The sum of
their two multisets has no repetitions, so the two lists are disjoint.

For a non-tempered $z$ use the residual quotient just obtained. The smaller
tempered induction $\pi_{\rm GL}\rtimes\sigma$ has distinct summand
classes $\pi_i$. Equality of two heads of $\Delta\rtimes\pi_i$ recovers
equal $\pi_i$ by `uniqueness`, hence equal indices
(`MixedInputs.outer_injective`). Now `MixedInputs.non_tempered` applies
`SemisimpleQuotient.heads` to the supplied surjection. It gives both
injectivity of the induction labels and a head representing every output.
All these heads are non-tempered by `positive`. For tempered $z$,
`extendsParam` makes every output tempered, and the first tempered
multiset bound gives injectivity. These deductions give `status` and `free`.

Finally `MixedInputs.disjoint` supposes two distinct labels $z,y$ have a
common induced summand. `status` rules out both mixed cases.

* For two tempered labels the common summand has one parameter. Equality
  of the two extended multisets allows `MixedBlocks.extend_injective` to
  cancel the conjugate dual GL term on the right and the GL term on the
  left. The residual parameters agree. Apply `TemperedBounds.separate` to
  the distinct residual labels at this parameter.
* For two non-tempered labels choose their standard presentations with
  inducing classes $\sigma,\tau$. Equality of these classes would give the
  same residual head, so $\sigma\ne\tau$. The common output head would
  recover a common constituent of $\pi_{\rm GL}\rtimes\sigma$ and
  $\pi_{\rm GL}\rtimes\tau$ by `uniqueness`. This contradicts
  `TemperedBounds.separate` at the fixed smaller parameter $\phi_0$.

The conclusion concerns the summands of each induction and the images for
distinct residual classes. Repeated inducing occurrences may still produce
repeated target packet occurrences. The transfer, tempered packet theory,
Langlands classification properties and semisimple quotient maps remain the
explicit inputs described with the statement.
