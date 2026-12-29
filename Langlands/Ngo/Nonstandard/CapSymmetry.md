# Reflection from a geometric degree-two operator

The symmetry argument for supports in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.2–7.3, uses Poincaré duality. This module gives a sufficient condition for the stronger [equivariant reflection](../Support/CharacterSymmetry.md) used to track the same character. It works over the geometric base with Tate twists trivialized. It assumes the isomorphism part of relative hard Lefschetz.

For a morphism $L:A\to A[2]$, `lefschetzStep` applies the middle truncation in degree zero to
$$
A[n]\xrightarrow{L[n]}(A[2])[n]\simeq A[n+2].
$$
`lefschetzPower` composes these maps $k$ times from degree $n$ to a specified degree $m=n+2k$. The zeroth power uses transport along $m=n$. With $c=s+d$, `HasLefschetzPowers` requires that the power $c-n$ from $n$ to $2c-n$ be an isomorphism whenever $n<c$.

`PerverseCommutes` compares the two composites of an endomorphism $f$ with $L$ after applying each perverse cohomology functor. Commutation on the complex implies this condition by functoriality. Naturality of the shift comparison gives commutation with `lefschetzStep`, and induction gives commutation with all powers. Thus `HasLefschetzPowers.reflection` produces intertwining isomorphisms when the group operators in every degree come from such lifts $f$. The lifts need only realize the prescribed actions in those degrees. No multiplication law on the chosen lifts is needed.
