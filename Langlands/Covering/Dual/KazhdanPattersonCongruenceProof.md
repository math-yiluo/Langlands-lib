# The congruence lattice of the Kazhdan–Patterson form

`Langlands.Covering.Dual.kazhdanPattersonCongruence` proves
`Langlands.Covering.Dual.KazhdanPattersonCongruenceStatement`, stated in the
module `Langlands.Covering.Dual.CoverDualInstances`. For integers \(r \ge 0\)
and \(c\), a degree \(n > 0\) and \(y \in \mathbb Z^r\), the vector \(y\) lies
in the congruence lattice
`congruenceLattice (kazhdanPattersonForm r c).polarBilin n` exactly when

- \(n\) divides \(y_i - y_j\) for all \(i, j\), and
- \(c_{n,r} = n / \gcd(2cr + r - 1, n)\) divides \(y_i\) for every \(i\).

The congruence lattice of a bilinear form \(B\) is
\(\{y : n \mid B(y, z) \text{ for all } z\}\) (`congruenceLattice`, module
`Langlands.Covering.BrylinskiDeligne.CongruenceLattice`). In the statement the
gcd is `Int.gcd (2 * c * r + r - 1) n` and the quotient is integer division,
which is exact here because the gcd divides \(n\).

## Source

Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for
Brylinski–Deligne extensions*, Astérisque 398 (2018), §16.2, printed p. 267
(one-based PDF p. 285 of the volume), registered as
`gan-gao-2018-langlands-weissman-program`. There the Weyl-invariant bilinear
form on the cocharacter lattice \(Y = \bigoplus \mathbb Z e_i\) of
\(\mathrm{GL}_r\) is \(B(e_i, e_i) = 2c\) and \(B(e_i, e_j) = 2c + 1\) for
\(i \ne j\). With \(c_{n,r} = n/\gcd(2cr + r - 1, n)\) the source states
"It follows"
\(Y_{Q,n} = \{\sum m_i e_i : m_i \equiv m_j \bmod n,\ c_{n,r} \mid m_i\}\).
It gives no proof. The proof below is a direct computation.

## Proof

Write \(S = \sum_i y_i\) and \(B\) for the polarization of
`kazhdanPattersonForm r c`. By `polarBilin_kazhdanPattersonForm` (module
`Langlands.Covering.Dual.CoverDualInstances`),
\(B(y, z) = (2c + 1)\,S \sum_j z_j - \sum_i y_i z_i\). This is the form of
the source.

**Pairing with basis vectors.** `polarBilin_kazhdanPattersonForm_single`
computes \(B(y, e_j) = (2c + 1) S - y_j\), with \(e_j\) = `Pi.single j 1`.

**Reduction of membership.**
`mem_congruenceLattice_kazhdanPattersonForm_iff` proves that \(y\) lies in
the lattice exactly when \(n \mid (2c + 1) S - y_j\) for every \(j\). One
direction tests \(z = e_j\). For the other, the formula for \(B\) rewrites
as \(B(y, z) = \sum_j z_j \bigl((2c + 1) S - y_j\bigr)\), and \(n\) divides
each term.

**Cancelling the gcd.** `dvd_mul_iff_ediv_gcd_dvd` proves that for integers
\(m\), \(x\) and \(n \ne 0\), with \(g = \gcd(m, n)\),
\(n \mid m x\) exactly when \(n / g \mid x\). Write \(n = (n/g)\,g\) and
\(m = (m/g)\,g\). If \(n \mid m x\), then \((n/g)\,g \mid (m/g)\,x\,g\).
Cancelling \(g \ne 0\) gives \(n/g \mid (m/g)\,x\). The quotients \(n/g\)
and \(m/g\) are coprime (`Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right`), so
\(n/g \mid x\). Conversely, \(n/g \mid x\) and \(g \mid m\) give
\((n/g)\,g \mid x\,m\).

**The main theorem.** Put \(m = 2cr + r - 1\). For every \(j\),
\[
(2c + 1) S - y_j = (2c + 1) \sum_i (y_i - y_j) + m\, y_j ,
\]
since \(\sum_i (y_i - y_j) = S - r y_j\).

- *Forward.* Suppose \(n \mid (2c + 1) S - y_j\) for every \(j\).
  Subtracting the conditions at \(j\) and \(i\) gives \(n \mid y_i - y_j\).
  Then \(n\) divides \(\sum_i (y_i - y_j)\), so by the identity
  \(n \mid m\, y_j\). Cancelling the gcd gives \(n / \gcd(m, n) \mid y_j\).
- *Backward.* If \(n \mid y_i - y_j\) for all \(i, j\), then \(n\) divides
  the first summand of the identity. If moreover
  \(n / \gcd(m, n) \mid y_j\), then cancelling the gcd gives \(n \mid m\,y_j\),
  which is the second summand.

The case \(r = 0\) needs no separate argument: all sums are empty and both
sides of the equivalence hold.

## Declarations

- `dvd_mul_iff_ediv_gcd_dvd`: for \(n \ne 0\),
  \(n \mid m x \iff n / \gcd(m, n) \mid x\).
- `polarBilin_kazhdanPattersonForm_single`:
  \(B(y, e_j) = (2c + 1) \sum_i y_i - y_j\).
- `mem_congruenceLattice_kazhdanPattersonForm_iff`: membership in the
  congruence lattice is \(n \mid (2c + 1) \sum_i y_i - y_j\) for every \(j\).
- `kazhdanPattersonCongruence`: the proof of
  `KazhdanPattersonCongruenceStatement`.

The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
