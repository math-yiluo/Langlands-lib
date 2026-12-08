# Scaling the additive character of Whittaker functionals

In Section I.3 Kazhdan and Patterson (*Metaplectic forms*, printed p. 77) assume that the additive
character has conductor \(\mathcal O\). This file removes that assumption for dimensions of spaces of
Whittaker functionals: every nontrivial additive character \(\psi\) has a rescaling
\(x \mapsto \psi(ax)\) of conductor \(\mathcal O\), and the Whittaker functionals for \(\psi\) and for
\(\psi(a\,\cdot)\) on any representation of the cover of \(\mathrm{GL}_{r+1}\) form spaces of the
same dimension.

Notation: \(\mathfrak p^k\) is `FML.lattice F k`, the elements of order at least \(k\).

## Conductors

- `exists_lattice_subset_of_mem_nhds`: the lattices \(\mathfrak p^k\) form a basis of neighborhoods
  of \(0\). For an open neighborhood \(U\), the compact set \(\mathcal O \setminus U\) is covered by the
  increasing open sets \(F \setminus \mathfrak p^N\), hence by one of them.
- `exists_lattice_trivial`: \(\psi\) is trivial on some \(\mathfrak p^k\). On a lattice inside
  \(\{z : |\psi(z) - 1| < 1/2\}\), all powers of \(\psi(z)\) stay in that disc, so \(\psi(z) = 1\)
  (`complex_eq_one_of_forall_norm_pow_sub_one_lt`).
- `exists_conductor`: there is \(k\) with \(\psi\) trivial on \(\mathfrak p^k\) and not on
  \(\mathfrak p^{k-1}\): the least \(k\) at which \(\psi\) is trivial on \(\mathfrak p^k\); such \(k\) are
  bounded below because \(\psi\) is nontrivial.
- `exists_scale_conductor_zero`: with \(a = \varpi^k\), the character \(\psi(a\,\cdot)\)
  (`UnitaryAdditiveCharacter.scale`) is trivial on \(\mathcal O\) and nontrivial at some \(y\) of order
  at least \(-1\).

## Conjugation by the torus

`kpScalingDiagonal r a` is \(t = \mathrm{diag}(a^r, a^{r-1}, \ldots, a, 1)\), so that
\(t_i = a\, t_{i+1}\) (`kpScalingDiagonal_castSucc`). Let \(x\) be its distinguished lift
\(s(t)\), which normalizes the lifted upper unipotent group (`conj_mem_kpWhittakerSubgroup`).

- `kpWhittakerCharacter_conj`: \(\theta_\psi(x u x^{-1}) = \theta_{\psi(a\cdot)}(u)\) for \(u\) in
  the lifted upper unipotent group. The projection of \(x u x^{-1}\) has superdiagonal entries
  \(t_i u_{i,i+1} t_{i+1}^{-1} = a\, u_{i,i+1}\).
- `rank_kpWhittakerFunctionals_scale`: for every representation \(\rho\) of the cover,
  \(\ell \mapsto \ell \circ \rho(x)\) is a linear isomorphism from the Whittaker functionals for
  \(\psi\) to those for \(\psi(a\,\cdot)\), with inverse \(m \mapsto m \circ \rho(x^{-1})\). Hence the
  two spaces have the same dimension.
