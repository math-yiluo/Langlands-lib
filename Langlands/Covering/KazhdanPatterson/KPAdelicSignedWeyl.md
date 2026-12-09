# Signed Weyl words and simple coroots in the adelic cover

Write \(W(a)\) for the signed Weyl root word at an idele \(a\), and write
\(L(a)=W(a)W(-1)\) for the canonical coroot lift. These are the adelic
versions of the local rank-one words used in Kazhdan and Patterson,
*Metaplectic forms*, §I.2. The root lifts are defined for a coefficient
group killed by the covering degree \(n\).

`kpAdelicWeylRootLift_inv_mul` proves
\[
W(1)^{-1}W(a)=L(a^{-1}).
\]
It chooses restricted representatives for the three lifts, uses the
homomorphism from the restricted product to the adelic cover, and applies
`kpLocalWeylRootLift_inv_mul` at each completion.

`kpAdelicSignedWeyl_apply` compares the action of \(W(-1)\) on the left
with that of the inverse of the rational splitting of the transposition.
The preceding equality at \(a=1\) gives \(W(-1)=W(1)^{-1}\).
The word \(W(1)\) is the rational lift of the permutation matrix multiplied
on the right by a diagonal matrix with \(-1\) in the \(i\)-th position.
After inversion this diagonal lift lies on the left. Left invariance under
the rational diagonal splitting therefore gives equality of the function
values.
