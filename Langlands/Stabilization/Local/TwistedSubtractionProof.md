# The measured recursion and its compact bound

`twistedSubtraction` proves `TwistedSubtractionStatement`.
At each node `twistedCentralStable` gives the quotient map of the
ambient space and the ordinary compact term on the stable geometric
space of the Levi. For each proper representative,
`twistedCentralTransfer` constructs the transfer and identifies its
value on centrally averaged transfer pairs. These maps constitute the
required construction. They determine it uniquely since tests cover
the ordinary quotient, the matching equations determine the transfers,
and evaluation on finite presentations determines the ordinary terms.

Evaluate the dual-valued subtraction at a geometric distribution.
Induction on the dimension of the derived Lie algebra shows that the
result coincides with the scalar recursion. In the induction step
evaluation distributes over subtraction, the finite sum and each
coefficient, and the lower identities apply at lifts of the transferred
classes. Applying the equality to a lift gives `Construction.row_eval`.
The scalar recursion and `StableSystem.formula_iff` now give the
displayed subtraction and the criterion for a simultaneous stable
solution.

For the bounds, index the ordinary terms by pairs consisting of a
geometric distribution and any set carrying it. Their compact bounds
follow from `twistedCentralStable` by uniqueness. Apply
`StableSystem.stableSupport` with this index set, then use
`Construction.row_eval` for the bound on the lifted stable classes.
