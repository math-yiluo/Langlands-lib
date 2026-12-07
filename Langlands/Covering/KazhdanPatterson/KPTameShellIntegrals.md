# Shell integrals of an additive character on a nonarchimedean local field

Let \(F\) be a nonarchimedean local field with valuation ring \(\mathcal O\),
uniformizer \(\varpi\) (`LocalField.uniformizer F`), order `FML.ord F` and
residue field \(k_F\). Let \(\psi\) be an additive character of \(F\) that is
trivial on \(\mathcal O\) and nontrivial on some element of order \(\ge -1\)
(conductor \(\mathcal O\)). This file evaluates the integrals
\[
  \int_{\operatorname{ord} t = k} \psi(t^{-1})\,\Phi(t)\,dt
\]
over the shells of fixed order, for functions \(\Phi\) that are invariant under
multiplication by units congruent to one. Shells of order \(k\ge 2\) contribute
nothing, the shell of order one gives a Gauss sum of the residue field, and the
shells of order \(k\le 0\) give a character sum of the residue field.

These are the shell integrals in the computation of the rank-one intertwining
operator on Whittaker functionals by Kazhdan and Patterson (*Metaplectic forms*,
Section I.3: the Gauss sum \(g\) and Lemma I.3.3 on printed pp. 77–78, its proof
on pp. 81–83), where the integrand is a matrix coefficient of the diagonal element
attached to \(t\) and \(\psi\) has conductor \(\mathcal O\).

## Characters on subgroups

`setIntegral_addChar_eq_zero` states that the integral of an additive character
over a measurable subgroup \(L\) of an additive group, for a left-invariant
measure, vanishes when the character is nontrivial on an element of \(L\):
translating by that element multiplies the integral by a value different from one.

## Lattices and shells

The lattices are `FML.lattice F j`, the elements of order at least \(j\in\mathbb Z\).
`ord_uniformizer_zpow` gives \(\operatorname{ord}\varpi^j=j\), and
`lattice_eq_image` identifies `FML.lattice F j` with \(\varpi^j\mathcal O\); hence
the lattices are compact, open and closed (`isCompact_lattice`, `isOpen_lattice`,
`isClosed_lattice`).

`ordShell k` is the set of elements of order exactly \(k\in\mathbb Z\). By
`ordShell_eq_diff` it is `FML.lattice F k` minus `FML.lattice F (k + 1)`; it is
compact (`isCompact_ordShell`), measurable for a Borel structure
(`measurableSet_ordShell`) and does not contain zero (`ne_zero_of_mem_ordShell`).

Order computations used below: `ord_one_add_eq_zero` (\(1+x\) has order zero when
\(x\) has positive order), `le_ord_mul` (lower bounds on orders add under
multiplication), `ord_inv_of_eq` and `ord_mul_one_add`. With
`residueAbsoluteNNReal_one_add` and `BaseChange.map_mul_residueAbsolute`,
`measurePreserving_mul_one_add` shows that \(t\mapsto(1+x)t\) preserves every
additive Haar measure when \(x\) has positive order.

## Shells of order at least two

For \(k\ge 2\), \(x\) of order at least \(k-1\) and \(t\) of order \(k\),
`addChar_inv_mul_one_add` gives \(\psi(((1+x)t)^{-1})=\psi(t^{-1})\,\psi(-x t^{-1})\):
indeed \(((1+x)t)^{-1}=t^{-1}-x t^{-1}+x^2t^{-1}(1+x)^{-1}\), and the last term
has order at least \(k-2\ge 0\).

`setIntegral_ordShell_addChar_inv_eq_zero` states that
\(\int_{\operatorname{ord}t=k}\psi(t^{-1})g(t)\,dt=0\) for \(k\ge 2\), every additive
Haar measure, every continuous \(\psi\) as above, and every \(g\) continuous on the
shell with \(g((1+x)t)=g(t)\) for \(x\) of order at least \(k-1\). The proof
changes variables by \(t\mapsto(1+x)t\), which turns the integral \(I\) into
\(\int\psi(t^{-1})g(t)\psi(-xt^{-1})\,dt\); it averages this identity over \(x\) in
the lattice \(L\) of order \(k-1\), exchanges the integrals (Fubini on the compact
set \(L\times\text{shell}\), with the restricted measures, which are finite; \(F\)
is second countable by `HarmonicAnalysis.GeneralLocalField.secondCountableTopology`),
and uses that \(x\mapsto\psi(-xt^{-1})\) is a character of \(L\) that is
nontrivial at \(x=-yt\), where \(\psi(y)\neq1\). So \(\operatorname{vol}(L)\,I=0\)
with \(0<\operatorname{vol}(L)<\infty\).

## Residue classes

`residueLift a` is a chosen element of \(\mathcal O\) with residue class \(a\)
(`residueLift_mem`, `residue_residueLift`). `residue_eq_residue_iff`: two integral
elements have the same residue iff their difference has positive order;
`ord_residueLift_of_ne_zero`: the lift of a nonzero class is a unit.

For \(a\in k_F\), `shellCell k a` is the set of \(t\) with
\(t-\varpi^k\tilde a\) of order at least \(k+1\). For units \(a\) these cells are
contained in the shell of order \(k\) (`shellCell_subset_ordShell`), pairwise
disjoint (`pairwise_disjoint_shellCell`), cover the shell
(`ordShell_eq_iUnion_shellCell`) and have the volume of the lattice of order
\(k+1\) (`measure_shellCell`).

`setIntegral_ordShell_eq_finsum`: if \(f\) is invariant on the shell of order \(k\)
under translation by the lattice of order \(k+1\), then
\[
  \int_{\operatorname{ord}t=k} f(t)\,dt
  = \operatorname{vol}(\mathfrak p^{k+1})\sum_{a\in k_F^\times} f(\varpi^k\tilde a),
\]
since \(f\) is constant on each cell.

## The Gauss shell and the shells of nonpositive order

`residueAddChar ψ hψ0` is the additive character \(\psi_0(a)=\psi(\varpi^{-1}\tilde a)\)
of \(k_F\); it is well defined because \(\psi\) is trivial on \(\mathcal O\), it
satisfies \(\psi_0(\bar x)=\psi(\varpi^{-1}x)\) for \(x\in\mathcal O\)
(`residueAddChar_residue`), and it is nontrivial when \(\psi\) is nontrivial on
an element of order \(\ge-1\) (`residueAddChar_ne_one`).

`setIntegral_ordShell_one_eq_gaussSum`: let \(\Phi\) be invariant on the shell of
order one under the lattice of order two, and let \(\chi\) be a multiplicative
character of \(k_F\) with \(\Phi(\varpi\tilde a)=\chi(a)\Phi(\varpi)\) for
\(a\in k_F^\times\). Then
\[
  \int_{\operatorname{ord}t=1}\psi(t^{-1})\Phi(t)\,dt
  =\operatorname{vol}(\mathfrak p^{2})\;G(\chi^{-1},\psi_0)\;\Phi(\varpi),
\]
with Mathlib's Gauss sum \(G(\chi^{-1},\psi_0)=\sum_{b\in k_F}\chi^{-1}(b)\psi_0(b)\)
(`gaussSum`). On the cell of \(\varpi\tilde a\) the function
\(\psi(t^{-1})\) is constant (`addChar_inv_add_of_mem_ordShell_one`) and equals
\(\psi_0(a^{-1})\); reindexing \(a\mapsto a^{-1}\) and adding the vanishing term at
\(b=0\) (`sum_eq_sum_units_of_map_zero`) gives the Gauss sum.

`setIntegral_ordShell_of_nonpos`: for \(k\le0\), with the analogous hypotheses on
the shell of order \(k\) (invariance under the lattice of order \(k+1\) and
\(\Phi(\varpi^k\tilde a)=\chi(a)\Phi(\varpi^k)\)),
\[
  \int_{\operatorname{ord}t=k}\psi(t^{-1})\Phi(t)\,dt
  =\operatorname{vol}(\mathfrak p^{k+1})\Bigl(\sum_{a\in k_F}\chi(a)\Bigr)\Phi(\varpi^k),
\]
because \(\psi(t^{-1})=1\) when \(t^{-1}\) is integral. The character sum is
\(|k_F^\times|\) for trivial \(\chi\) and zero otherwise (Mathlib's
`MulChar.sum_eq_zero_of_ne_one`).
