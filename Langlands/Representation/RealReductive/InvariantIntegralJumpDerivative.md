# Derivatives of linear combinations on the ρ-cover

These internal lemmas justify using the ordinary derivative bounds of
`InvariantIntegralRegularityStatement` for the transformed operators in
`InvariantIntegralJumpIdentityStatement`.

`Jump.smoothD` writes a directional derivative in a lifted exponential
chart as the Fréchet derivative evaluated at a constant vector. It uses
local differentiability near the origin to obtain this equality of germs.
Thus smoothness on the imaginary-regular locus is preserved. The locus
is open as a finite intersection of conditions that continuous root
characters avoid one.

`wordAdd` proves the formula for a word acting on `F + b • B` by induction.
At a given point the short exponential line stays in the locus, so the
induction hypothesis holds along the line near zero. The two restricted
functions are differentiable there at zero, which justifies adding their
derivatives. Setting `b = −1` gives `wordSub`. On the smaller regular
locus `regularEq` transports equality through each derivative using
openness, without any smoothness assumption.

`tendstoTwist` proves convergence of transformed words from convergence
of every ordinary word at a fixed point. The induction keeps an arbitrary
ordinary word `l` acting after the transformed word. Removing the first
transformed letter gives two terms by `wordAdd`. Their ordinary words
are `l` with one extra letter appended, respectively `κz` and `V`.
Convergence follows by addition and multiplication by a fixed scalar.
