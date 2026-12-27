# Absolute Galois cohomology of the two character actions

Let $\rho$ be an action of a finite group $\Gamma$ on a root pairing with
lattices $X,Y$. Let $\pi:\Delta\to\Gamma$ be a locally constant surjective
homomorphism, where $\Delta$ is a group with compact topology.
`ContinuousClasses` uses the classes admitting a locally constant
representative, as appropriate for the discrete lattice $X$.
`CharacterCohomology.card_continuous` derives

$$
 |H^1_{\rm cont}(\Delta,X)|=|\operatorname{tors}(Y_\Gamma)|
$$

for the action through $\pi$. This is the inflation step extending the
finite calculation of `PairedCharacterCohomology`.

Inflation of cocycles respects change of cochain. If two inflated cocycles
are cohomologous, the same cochain relates their antecedents by surjectivity
of $\pi$. Conversely a locally constant cocycle on $\Delta$ has finite
image by compactness. On the kernel of $\pi$ it is a homomorphism, so its
image there is a finite subgroup of a torsion-free group and is trivial.
The cocycle is therefore constant on fibres. Composing it with a section of
$\pi$ gives a cocycle on $\Gamma$ inflating to the original one. The proof
of bijectivity uses only torsion-freeness of the coefficient group. The
character lattice has this property because it is free over $\mathbb Z$.

For a finite Galois extension $N/K$ and any $K$-embedding $j:N\to K^{\rm sep}$,
`absolute` pulls the finite action back along the restriction determined by
$j$. This restriction is surjective and continuous with discrete target.
Thus `card_absolute` applies the calculation to the absolute Galois group.

For `PairedCut.JointLift`, take $K$ to be the quotient function field and
$N$ the common finite lift field. For any such $j$ and the frame and Levi
directions of the paired interval, assuming lattice compatibility at the
specified prime, `character_orders` applies `card_absolute` to the two
corrected actions. It identifies the two cohomology orders with the orders
of `relations₁` and `relations₂`, respectively. The comparison with a
volume of an adelic quotient requires a separate argument.
