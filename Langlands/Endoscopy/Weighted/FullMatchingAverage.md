# The regular sum on matching pairs

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
p. 153, (1)–(2), restricts the matching pairs to twists whose torsion
class meets the hyperspecial Levi coset. For `V : D₀.Full` and a
refinement `J : D₀.Refined`, `average_pairs` gives (2) in the form

\[
  \frac{1}{h}\sum_{p=(y,X)}
  [Z_M(\phi(p))(F):M_{\phi(p)}(F)]\,
  \operatorname{transferTerm}(\operatorname{label}(p)).
\]

Here \(h\) is the number of surviving twists and \(X\) runs over the
ordinary Lie class quotient for the smaller Levi. The index is
`J.componentIndexAt p`. The original summand `transferTerm` includes
the reciprocal component index, and `V.summand` is the product of the
transfer factor with the integral using the connected centralizer
quotient. All three averages use finite types, available from
`V.finite_all` and `J.finite_pairs` and restriction to a subtype.

`label_restrict` compares the original label of the full matching pair
with the one for the numbered twist and common class. The equivalence
`restrictEquiv` preserves the product, so separation of rational classes
gives equality. `summand_restrict` then transports the index to the
product and cancels it against the nonzero denominator.

`average_surviving` reindexes `CommonTwists.average` first by the
actual twists and ordinary Lie classes and then by the surviving
subtype of the full set. Reindexing back over the first set with the
index displayed gives `average_pairs`. For `average_all`, transport a
hypothetical conjugacy into the unit from the label to the product.
The support theorem would force the pair to survive. Thus a discarded
label misses the unit and its integral vanishes by the kernel property
of evaluation on the unit. Restoring these zero terms leaves the same
average, still divided by the number of surviving twists.
