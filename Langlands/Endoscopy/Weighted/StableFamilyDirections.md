# Invariant Levi directions from the full row of a stable family

Let $L$ be a `StableLieFamily` for the Levi with root set $R$ in a based datum $D$ with action $\sigma$. The full row has a local Levi with an invariant integral functional cutting out its roots, by `LocalLevi.invariantCut`. Write $f$ for a choice of this functional and $a$ for the character lattice identification of the full row with $D$. Then `StableLieFamily.cutDirection` is $f\circ a^{-1}$.

The action compatibility of $a$ proves invariance by writing a character as $a(y)$. Since the full row contains every root index, every index of $D$ lifts to an index of that row. Compatibility with roots and with the Levi root set gives
\[
 i\in R\quad\Longleftrightarrow\quad (f\circ a^{-1})(\alpha_i)=0.
\]
This proves `StableLieFamily.invariantCut`. When the simple roots are preserved as a set, the first conclusion of `invariantLeviDirections` supplies an invariant integral direction nonzero on every root. Restricting its nonvanishing to $R$ gives the second ingredient of `StableLieFamily.leviDirections`. This derivation needs no spanning assumption on the simple coroots.

For a paired datum, the common action preserves the first simple system. Thus the first stable family supplies the directions required to construct `PairedCut.splitting`. The conditional theorem `pairedLocalIdentity_of_peeling` assumes that in good characteristic, for each choice of directions and invariant frame, this splitting satisfies `PeelingAt` at all unramified stages above some residue cardinality bound. That input includes the geometric comparisons for positive rows in the presence of paired regular Cartan values at infinity. Applying `PairedAt.of_large_peeling` to each corresponding integral regular pair proves `PairedLocalIdentity` under this assumption. The module does not establish `PeelingAt`.
