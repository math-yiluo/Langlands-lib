# The induced base of the endoscopic root datum

`Langlands.Ngo.kappaBase` proves `Langlands.Ngo.KappaBaseStatement` from
`Langlands.Ngo.Endoscopy.Roots`. For every based datum $D$ and every complex
point $\kappa$ of the dual torus, there is a unique base of `kappaRootDatum D κ`
whose positive roots and positive coroots are the restrictions of those of $D$.

The convention comes from Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§1.8, p. 17 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The ambient pinning gives the connected dual centralizer a maximal torus and a
Borel. Its roots correspond to the coroots of $D$ selected by $\kappa$. The
proof below concerns the integral root data alone. It applies also to an empty
subsystem and requires no finite-order hypothesis on $\kappa$.

## Existence

For a base $B$, `signs_of_simple` shows that an integral linear functional
strictly positive on the simple roots detects $B$-positivity and is nonzero
on every root. Induction by addition of a simple root proves strict positivity
on each positive root. For any remaining root the opposite is positive, so
linearity gives a strictly negative value.

Let $y$ be the sum of the positive coroots for the flipped ambient base, and put
$f(x)=\langle x,y\rangle$. Applied to that flipped base,
`WeylCharacter.pairing_sum_positiveRoots_eq_two` gives $f(\alpha_i)=2$ on
every ambient simple root. Thus $f$ is regular even after restricting the root
indices. `RootDatumCoweightFace.exists_base_support` applied to $y$ produces an
integral base $b$ of the subsystem with support the indecomposable $f$-positive
roots there. In particular $f$ is positive on the simple roots of $b$.

For the coroots, compose $f$ with the ambient canonical copolarization to obtain
$g$ on the cocharacter lattice. `dual_polarization_root_pos_iff` applied to the
flipped datum gives $g(\alpha_i^\vee)>0$ exactly when $f(\alpha_i)>0$.
Each base and its flip have the same simple indices. Hence $g$ is positive on
the simple coroots of both bases. Applying `signs_of_simple` to both bases and
both flips gives the two equivalences in `IsKappaBase` since the two embeddings
of the subsystem simply restrict the ambient ones.

## Uniqueness

Suppose $B$ and $C$ give the same positive roots. Induct on a $C$-positive root
by addition of a $C$-simple root, maintaining that the root is $B$-positive and
that if it is $B$-simple then it is $C$-simple. The initial case follows from
agreement of signs. In the addition step both summands have strictly positive
integral $B$-height, so their sum cannot have the height one of a $B$-simple
root. This gives `support_subset_of_same_signs`. Interchanging the bases gives
equality of supports, which determines the base since all its other fields are
proofs. Applying this argument to the root equivalences in `IsKappaBase`
proves uniqueness.
