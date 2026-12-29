# The source character on a shifted exponential row

For a single twist, let `D` be an `ExponentialRow` in a Levi \(G\). Its source extension has a character on the rational Levi, transported by `D.equiv`. The structure `D.SourceParameter P` presents this character by a torus complex pairing for a simply connected derived cover of \(G\) and a placement `P` of the stabilizer torus. The covering and pairing for the weight on a larger ambient group may be different.

The proof specializes `TorusAbelianization.character_eq_of_toral_commutator` from `ToralCommutatorLift`. The row splits its initial exponential as \(bt\) and its exponential at \(x\) as \(gbg^{-1}t\) in geometric points of the Levi. Here \(g\) and \(b\) denote images of the upper transporter and the fixed upper stabilizer element. The shift \(t\) is common. `toral` uses the pinned chart to identify the stabilizer downstairs and `P.intoTorus` to place its image in the Levi torus. This applies both to \(b\) and to each \(g^{-1}\sigma(g)\).

The commutator therefore lifts to a rational point of the derived cover. `value` gives equality of the two character values and `multiplier` gives value one on the row exponential times the inverse initial exponential. The argument uses only the chosen row, with no joint unramified splitting requirement across twists.
