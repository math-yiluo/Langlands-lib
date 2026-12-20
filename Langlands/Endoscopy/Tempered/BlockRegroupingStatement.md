# Regrouping signed blocks with Haar measure and Whittaker data

Let \(I\) be a finite set of block occurrences with widths \(d_i\), a
permutation \(\sigma\) preserving these widths, and signs
\(\epsilon_i\in\mathbb Z/2\). For every width \(r\), take a second
countable, locally compact Hausdorff group \(H_r\) with its Borel structure
and a continuous involutive group automorphism \(\theta_r\).
`permuteBlocks` sends a tuple \(x\) to the tuple
\[
 (Tx)_i=\theta_{d_i}^{\epsilon_i}(x_{\sigma(i)}),
\]
transporting the entries along the equality of widths.

`BlockRegroupingStatement` asserts that one can choose `CycleCoordinates`
\(C\), a width \(n_j\) per cycle and a positive integer \(\ell\), independently
of the groups. The positions \(p(j,k)\) enumerate the occurrences bijectively,
with width \(n_j\) and with \(\sigma\) advancing \(k\) modulo \(m_j+1\).
The sign \(t_j\) of a cycle is the sum of its signs, so
\(\sum_i\epsilon_i d_i=\sum_j t_j n_j\) modulo two.

The change bits \(c_{jk}\) start at zero. For labels in any set with an
involution \(D\), a signed fixed tuple has
\(D^{c_{jk}}b_{p(j,k)}=b_{p(j,0)}\), and a negative cycle forces this
first label to be fixed by \(D\). For the groups, \(T^\ell=1\), and
there is a topological group isomorphism
\[
 \alpha:\prod_i H_{d_i}\longrightarrow\prod_j H_{n_j}^{m_j+1},\qquad
 \alpha(x)_{jk}=\theta_{n_j}^{c_{jk}}(x_{p(j,k)}).
\]
In the new coordinates each cycle shifts left, using
\(\theta_{n_j}^{t_j}\) on the wrap from the first to the last position.

* For any Haar measure \(\mu_r\) per width, \(\alpha\) carries the
  original product to the iterated product with one copy of \(\mu_{n_j}\)
  at each position of cycle \(j\).
* Given subgroups \(N_r\) and characters \(\chi_r\) preserved by
  \(\theta_r\) in the sense of `PreservesCharacter`, each cycle subgroup
  has a homomorphism into \(\prod_i N_{d_i}\) that becomes the inclusion
  on the single cycle axis under \(\alpha\). The product character pulls
  back to `cycleCharacter`.

This extends `SignedCyclesStatement` to block types that vary with width.
The measure assertion uses that a continuous involutive automorphism has
positive Haar modulus of square one. For the general linear factors the
character condition is the one in `GLCycleWhittakerStatement`. This
construction supplies the coordinate change for the twisted product in
`CycleNormalizationStatement`, motivated by the block separation in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.10 p. 30, Lemma 6.3.1 pp. 106–107 and §D.2 pp. 181–182.
The Haar measure is fixed by width. Identification with a particular
Levi measure and the transfer of character distributions are separate
questions.
