# Change of characteristic for the local standard identity

Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §8.7, p. 1817, compares the weighted identities for
fields with the same residue cardinality. Here the input identity is
`StandardLocalIdentity`, in the conventions of Halleck-Dubé, §16,
especially Theorem 16.6, p. 152. Its parameter is integral and generically
regular. The conclusion of `RootInduction.LocalData.of_laurent` is the
equation at **every** regular parameter of the target field. This includes
mixed characteristic targets.

## The diagram and the local equations

`transferData` takes the diagram of a `RootInduction` and uses its actual
projection, reachable induced rows and induced real frames. The evaluation
law in `IsCharacter` supplies the common function `E.inverseValue`, hence
the value of the inverse character on a cocharacter representing the
ordinary class. The character still depends on the lift of the original
endoscopic parameter. The diagram equation is definitionally the local
equation, including the Levi and ambient centre indices and the recursive
subtractions. No change of height or Haar convention is made.

The local data in both fields must be normalized on the ordinary group
and every induced group. The comparison uses integrality, the standard
measure normalization, quasi-splitness of the Levi and the proved
`weylUnitCentralizer`. It remains conditional on
`WeightedFacetIndependenceStatement`, `GeometricLie.OrdinaryKernelStatement`
and `ToralIntegralStatement`. `change_iff` applies the comparison in
`StandardLocalTransfer` to give the equivalence of the all-regular
assertions, using support in both fields.

`of_positive` needs support only in the target field. Under the chamber
and invariant frame hypotheses it applies the source assertion in the
common residue characteristic and transports the resulting integral
equations. `of_laurent` takes that source to be the Laurent series field
over the target residue field and uses the transported unramified quotient.
Both implications require the source local data and the
positive-characteristic assertion for them as inputs.

## Prime conditions

For rank at most $N$, `WaldspurgerGood N p` implies that $p$ does not
divide the absolute Weyl group order, by `groupGoodAt`. The splitting
quotient $\Gamma$ in Theorem 16.6 must also have order prime to $p$.
`splitting_order` derives this when the two actions are jointly faithful.
If $p$ divided the order, Cauchy's theorem would give an element of order
$p$. Both actions on the character lattice send it to the identity by
`lattice_eq_one_of_pow_prime`, since $N+2\le p$. This contradicts joint
faithfulness. For a fixed arbitrary finite quotient, `standard_prime_bound`
instead takes the maximum of its order and the eventual bound in
`waldspurgerGoodEventual`.
