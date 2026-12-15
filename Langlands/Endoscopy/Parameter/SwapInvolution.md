# Involutivity of the Deligne–Arthur interchange

`Langlands.Endoscopy.Parameter.swapInvolution` proves `SwapInvolutionStatement W N`
for every topological group $W$ and every natural number $N$. On nonarchimedean
A-parameters the Deligne coordinate $d$ comes before the Arthur coordinate $a$.
The Aubert interchange fixes $w \in W$ and sends $\psi$ to the map
$\widehat\psi((w,d),a)=\psi((w,a),d)$. This is the formula in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, §1.10, p. 29 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`),
where $W$ is a Weil group.

In `LocalGL`, `swapClass` applies `swapRep` on representatives. The same
change of basis still intertwines two conjugate representatives after
precomposition, so this operation descends to classes. By `Quotient.inductionOn`
it suffices to check the double interchange on the class of a representative
$\psi$. Its underlying homomorphism evaluates to

$$
\widehat{\widehat\psi}((w,d),a)=\widehat\psi((w,a),d)=\psi((w,d),a).
$$

Lean reduces the twice-permuted product to the original input by definition.
The proof fields in the homomorphism and the A-parameter subtype agree by proof
irrelevance, so `rfl` proves the equality of classes.
