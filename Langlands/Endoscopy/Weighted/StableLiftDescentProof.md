# Stable descent by recursion through the proper lifts

The theorem `stableLiftDescent` proves `StableLiftDescentStatement`
(module `Langlands.Endoscopy.Weighted.StableLiftDescent`). That statement
formulates, for a whole `StableTower`, the induction step of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §6.4 (p. 173), and the
vanishing used for the excluded cases of §6.1 (p. 158). Both parts are
proved by strong induction on the dimension `H.dim`, along the well-founded
relation `measure H.dim`. By `H.decrease` the dimension strictly decreases
from a node to each of its children, so the induction hypothesis applies
to every child.

## Vanishing

Suppose `raw i = 0` for every node `i`. At a node `i`, `StableTower.stable_eq`
writes the stable value as
\[
  \mathrm{raw}(i) - \sum_s [H.index(i,s)]^{-1}\, H.stable(\mathrm{raw})(H.child(i,s)).
\]
The first term is zero by hypothesis. Each summand is zero because the
induction hypothesis gives zero stable value at the child. Hence the stable
value at `i` is zero.

## Comparison with the distinguished term

Fix the families `D`, `A : TrivialLiftRow H i (D i)` and
`V : EpsilonValues (D i)` of the statement, and assume coherence
\[
  V_i.\mathrm{value}(q_{i,s}) = V_{H.child(i,s)}.\mathrm{value}(q_{H.child(i,s),1})
\]
together with the identity `raw i = epsilonDescentSum ...` at every node.
Here \(q_{i,s}\) is the proper lift `(A i).lifts (some s)` and \(q_{i,1}\) is
the base lift `(A i).lifts none`. At a node `i`, the steps of the proof are:

1. Using the induction hypothesis at each child and then coherence, the
   subtracted sum
   \(\sum_s [H.index(i,s)]^{-1} H.stable(\mathrm{raw})(H.child(i,s))\)
   equals \(\sum_s [H.index(i,s)]^{-1} V_i.\mathrm{value}(q_{i,s})\)
   (the local `hsum`, proved by `Finset.sum_congr`).
2. `StableTower.stable_eq` expands the stable value. The hypothesis replaces
   `raw i` by `epsilonDescentSum`, and `EpsilonValues.sum_eq` (true by
   definition) rewrites it as `endoscopicRegularSum (D i) (V i).value`.
3. `TrivialLiftRow.expand` writes this sum as
   \(V_i.\mathrm{value}(q_{i,1}) + \sum_s [H.index(i,s)]^{-1} V_i.\mathrm{value}(q_{i,s})\).
   The coefficient of the base lift is one and the coefficient of the proper
   lift \(q_{i,s}\) is \([H.index(i,s)]^{-1}\).
4. After `hsum`, the two sums over the proper lifts cancel
   (`add_sub_cancel_right`), leaving \(V_i.\mathrm{value}(q_{i,1})\).

The universe parameters of `stableLiftDescent` are those of the statement,
in the order `u`, `v`, `z`, `k`. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
