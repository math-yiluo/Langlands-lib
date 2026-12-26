# Assembly of separating tests

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, printed pp. 1238–1239, choose functions before (2) to
deduce the kernel implication (3). This module constructs the finite
part of such a pure test from local hypotheses. It treats the case
where the regular support and the two relative cuspidality conditions
of X.7.2, p. 1228, are witnessed at finite places.

Fix a `FiniteEpsilon.Family` and a distinguished family of auxiliary
rows \(d\). All tests belong to the prescribed local domains, including
the exceptional restrictions. The input is unconstrained within this
domain on a set of free places. At each remaining place \(i\), let
\(K_i\) list the competing rows to be killed. The required values are
\[
    c_i(d,f_i)=1,\qquad c_i(r,f_i)=0\quad(r\in K_i),
\]
where \(c_i\) evaluates the transferred Levi constant term in the
auxiliary convention of X.3.5 (1).

* At two or more places use `BlockTest` with an open region of
  regular elements avoiding the exceptional parameters. Its orbits
  miss the ambient-regular points of every Levi containing no
  conjugate of the fixed Levi. `ReadsRow` compares evaluations on the
  same ambient quotient up to an explicitly invertible scalar. The
  distinguished row occurs in the block. Competitors occur at other
  indices or on rational orbits disjoint from the block.
* At other prescribed places use a regular match away from the closed
  exceptional set. If competitors are present, assume one sharp
  projection preserving the allowed domain and reading the indicated
  Levi characters. The comparison uses the lifting maps at the end
  of X.7.4, p. 1234. The required difference from the chosen character
  at these places is the separation used in X.7.6–7, pp. 1236–1239.

The first assertion gives a single family with these values and with
the free inputs unchanged. For a singleton free place, `Isolates`
requires a finite expansion whose distinguished coefficient is
nonzero, two prescribed zeros at distinct other places for each
competitor, and vanishing of the displayed sum on the stated tests.
If such data are available for every allowed input, the row belongs
to `FiniteEpsilon.reached`. The expansion and its vanishing are
hypotheses in this implication. Existence of the globalizations
providing the local data and the density of the resulting rows are
separate questions.
