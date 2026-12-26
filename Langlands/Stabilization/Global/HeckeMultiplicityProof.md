# Ordinary multiplicities in an adelic Hecke fibre

`Langlands.Stabilization.Global.heckeMultiplicity` proves
`HeckeMultiplicityStatement` (module `HeckeMultiplicity`). This is the trace
expansion with actual isotypic multiplicities on one group, used in passing
from (3.4.13) to (3.4.14) in Arthur, *The Endoscopic Classification of
Representations*, pp. 151–152. Compare Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv:1206.0882v5,
(4.3.25)–(4.3.26), pp. 97–98.

Fix ordinary discrete data `D`, a map `q` on global Hecke classes, a radius
`t` and a class `c`. The three clauses of the statement come from the helper
modules `HeckeMultiplicityTrace` and `HeckeMultiplicityCopy`.

1. **Positivity.** For an isotypic part $a$ with finite-dimensional
   multiplicity space, `HeckeDiscrete.mult_pos_of_finiteDimensional` gives
   $m(a)>0$. The unit vector of the chosen copy is a nonzero element of the
   multiplicity space.
2. **Trace expansion.** Suppose the fibre operator `D.operator q t c f` is
   trace class. `HeckeDiscrete.fibreTrace` gives trace class of the
   compressions to every part $a$ of the fibre and to its chosen copy. It
   also gives the identity $\operatorname{tr}B_a=m(a)\,\chi_a(f)$ and the
   unconditional sum $\sum_a m(a)\,\chi_a(f)=\operatorname{tr}$ of the fibre
   operator. These come from the identity-twist case of
   `fixedIsotypicTrace` on each part and additivity of the trace over the
   orthogonal family of parts.
3. **Realization.** Suppose the fibre operator is trace class for every test
   $f$. Then for each part $a$ of the fibre, clause 2 makes every compression
   `D.copyOp a f` trace class. `HeckeDiscrete.copyTestAction` builds the
   restricted action on the chosen copy as a `TestAction` on the symmetric
   Hecke space for each symmetry `σ`, and
   `HeckeDiscrete.realizes_copyTestAction` shows that it satisfies
   `D.Realizes a σ`. The action is topologically irreducible, the identity
   intertwines it with the canonical action, and its traces are the
   characters $\chi_a$.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
