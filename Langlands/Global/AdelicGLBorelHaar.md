# Diagonal Haar modulus of the adelic upper triangular group

Let \(B\) be the group of upper triangular matrices in
\(\mathrm{GL}_r(\mathbb A_F)\) for a number field \(F\). For a diagonal
tuple \(d=(d_i)\) of ideles, `adelicBorelDiagonal_modularCharacter`
computes the modular character of the diagonal matrix in \(B\) as

\[
\delta_B(d)=\prod_{i<j}|d_i d_j^{-1}|_{\mathbb A_F}.
\]

In the modular-character convention of the theorem, right translation by
the diagonal matrix \(a=\operatorname{diag}(d)\) sends a left Haar
measure \(\mu\) to \(\delta_B(d)\mu\) by pushforward. The theorem
`measure_mul_borelDiagonal` gives the corresponding formula for the
measure of the translated set,
\(\mu(Sa)=\delta_B(d)^{-1}\mu(S)\), for every measurable \(S\) and every
inner regular left Haar measure \(\mu\) on \(B\).

The proof uses the Levi and unipotent radical of the singleton block
parabolic. The Levi is abelian, so its contribution to the semidirect
product modular character is one. On an upper unipotent entry
\((i,j)\), diagonal conjugation acts by multiplication by \(d_i d_j^{-1}\).
The triangular-coordinate modulus theorem multiplies the additive Haar
factors of these scalings. Each factor is the full idele norm by the
adelic scalar Haar formula. This derives the Borel formula from the
semidirect product and scalar Haar results.
