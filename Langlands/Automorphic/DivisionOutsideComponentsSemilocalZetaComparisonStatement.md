# Comparison of zeta quotients over a finite set of places

`Langlands.Automorphic.DivisionHeckeClass.DivisionOutsideComponentsSemilocalZetaComparisonStatement`
concerns two irreducible summands `T` and `T₁` of `L²([G'])` for the unit group `G' = Aˣ` of a
central division algebra `A` over a number field `E`. Both summands have the same prescribed
spherical Hecke characters at the finite places outside `Ω` and contain the prescribed
irreducible representation of the infinite adelic group (`IsOutsideComponentsMember`).

The proposition supplies a finite set `S` of finite places containing `Ω`, nontrivial unitary
additive characters `ψ w`, and additive Haar measures `meas w` on `E_w ⊗[E] A` for `w ∈ S`.
Both summands use these same characters and measures. At each `w ∈ S` it supplies rational
continuations `R w`, `R' w` and `R₁ w`, `R₁' w` satisfying `IsMemberZetaPair` at degree
`n = r + 1`, with `R w` and `R₁ w` nonzero. For all sufficiently large real `t` their products
satisfy

\[
\prod_{w\in S}\frac{R'_w(q_w^{-(1-t)})}{R_w(q_w^{-t})}
=c\prod_{w\in S}\frac{R'_{1,w}(q_w^{-(1-t)})}{R_{1,w}(q_w^{-t})},
\qquad c\in\mathbb C^\times .
\]

## Mathematical origin

In the comparison in Deligne–Kazhdan–Vignéras, B.1.e, choose the local components of a
nontrivial additive character of `𝔸_E / E` and the corresponding self-dual additive measures.
Factor the summands into local representations. The common spherical Hecke character
determines the unramified component at each finite place outside `Ω`. At infinity the
common irreducible representation embeds in the restrictions of both summands, which
identifies their archimedean factors.

The global equation of Godement–Jacquet, Theorem 13.8, relates zeta integrals at `s` and
`n − s`. For one-dimensional summands, the same equation comes from Poisson summation on the
division algebra, using the argument of Weil, Chapter XI, §2, with the automorphic character
in the integral. The change `s ↦ s + (n − 1)/2` gives the reflected parameter `1 − s`
for the shifted integrals.

Enlarge `Ω` to a finite set `S` containing the finite places where the split integral
models, spherical data or self-dual Fourier data are exceptional. In the Euler product
argument of Godement–Jacquet, Corollary 13.8, the basic data at each finite place outside `S`
have zeta integrals equal to the local `L`-factors with the volume-one multiplicative Haar
normalization. Those factors agree for the two summands, as do the local quotients at the
archimedean places. Choose local data with nonzero direct integral at each place of `S`
using Theorem 3.3. The local functional equation makes the resulting quotient independent
of these choices. At a place of `S`, the multiplicative measure induced by `meas w` in
`IsMemberZetaPair` scales both zeta integrals by the same positive constant with the
Fourier measure fixed. Dividing the two global equations leaves the proportionality over
`S`. Nonzero rational denominators have only finitely many roots, so the resulting
comparison of meromorphic functions gives the displayed comparison for large real `t`.

## Sources

- P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, 1984, B.1.e, printed pp. 80–81.
- R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, 1972, Theorem 3.3,
  printed pp. 30–31, and Theorem and Corollary 13.8, printed pp. 179–182.
- A. Weil, *Basic Number Theory*, 2nd ed., 1973, Chapter XI, §2, printed pp. 203–206.
- J. R. Getz, H. Hahn, *An Introduction to Automorphic Representations*, 2024,
  Theorem 5.7.1, printed p. 152.
