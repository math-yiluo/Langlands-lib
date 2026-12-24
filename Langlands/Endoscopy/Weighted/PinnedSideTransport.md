# Galois action on one pinned chart through a factored correction

Let `C : PinnedData R P` be pinned data over a nonarchimedean local field `F`
with separable closure `K`. Let $\sigma\in\operatorname{Gal}(K/F)$, and
suppose the correction of the conjugator factors as a torus point times a word
of pinned simple lifts:
$$
  \texttt{cocycle}\,\sigma=z\cdot n_l\qquad(\texttt{hc}).
$$
Let `W` be an automorphism of the common character lattice `D.X` that acts on
the Levi coordinates as $s_l$ after the Galois action (`hW`). This module
derives the torus, tangent and root clauses of `Chart.Realizes` for $\sigma$
from these data. The Weyl order is assumed invertible in `K` (`hw`).

## Torus points and toral vectors

* `weightEquiv_galoisAction`: the Galois action on the root datum acts on
  characters as `characterLattice.galoisRepresentation` of the torus over `F`.
* `adjoint_torus`: a torus point $t$ acts on a vector of weight $\chi$ by the
  scalar $\chi(t)$. `torus_comm`: torus points commute.
* `smul_torusPoint` and `galois_toralVector` specialize `smul_torus` and
  `galois_toral` of `Langlands.Endoscopy.Weighted.TorusGaloisTransport` to the
  pinned torus.

## The three clauses

* `torus_transport`: for a torus point $h$, the conjugate
  $\sigma\bigl(g\,h\,g^{-1}\bigr)$ equals $g\,h'\,g^{-1}$ for a torus point
  $h'$ with $\sigma(\chi(h))=(W\chi)(h')$ for all $\chi$. The proof sets
  $h'=n_l\,\sigma(h)\,n_l^{-1}$, which is a torus point by `PinnedWord.word_conj`.
  Then $\sigma(g)=g\,z\,n_l$ (`smul_g` with `hc`), and $z$ commutes with torus
  points. The character identity follows from `torusPoint_character`, the
  character identity of `word_conj`, and `hW`.
* `toral_transport`: for toral tangent vectors $\xi$ of a toral point $X$ and
  $\xi''$ of the changed point `changePoint W (galoisValues σ) X`,
  $\sigma(\operatorname{Ad}(g)\xi)=\operatorname{Ad}(g)\xi''$. By
  `smul_adjoint` and `galois_toralVector`, the left side is
  $\operatorname{Ad}(g)\operatorname{Ad}(z\,n_l)$ applied to the toral vector
  of `torusTangent σ ξ`. The word $n_l$ moves this toral vector to the toral
  vector of some $\xi'$ (`PinnedWord.word_toral`), and $z$ fixes toral
  vectors (`toralVector_fixed`). The vector $\xi'$ satisfies the same
  coordinate equations as $\xi''$, so the two coincide
  (`IsToralTangent.eq_of_isSplitTorus`).
* `root_transport`: assume `PinnedLiftGaloisStatement`, let `e` be an
  expansion with words `w`, and let $\sigma$ preserve the pinning. Suppose the
  transported word vector
  $\operatorname{Ad}(n_l\,n_{\sigma(w_a)})\,e_{\sigma(b(\mathrm{start}\,a))}$
  equals $\varepsilon$ times the word vector at a root $a'$ (`hε`). Then
  $$
    \sigma\bigl(\texttt{e.chart.root}\,a\bigr)
      =\bigl(\chi_{a'}(z)\,\varepsilon\bigr)\,\texttt{e.chart.root}\,a',
  $$
  where $\chi_{a'}$ is the Levi weight of the root $a'$. The proof applies
  `smul_adjoint` and `galois_vector`, then `hc`, and then `adjoint_torus` for
  the torus factor $z$ acting on the weight vector at $a'$ (`e.mem a'`).
