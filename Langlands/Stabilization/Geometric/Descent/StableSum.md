# Stable sum at a specified local representative

Arthur, *A stable trace formula II. Global descent*, §1, pp. 13–15,
(1.7) and (1.9), and Corollary 2.2(b), §2, p. 25, (2.9), motivate
`StableSum.Formula`. This is an expression for specified choices.
The ambient and descendant coefficients are the stable elliptic
coordinates in one solution of the geometric recursion of *A stable
trace formula I. General expansions*, §7, pp. 92–94. The number field
is in `Type` as in the arithmetic construction of `stableWeight`.

## The outer classes

`StableBase` fixes a quasi-split component of $G$, a stable ambient label
$e$, and a local semisimple tuple in the height domain. Its central
orbit belongs to the block of $e$. The projected tuple $x$ lies in
the corresponding component of $Q=G/Z$ and the local preimages of
its neutral centralizers are quasi-split. The sum uses `StableFibre`
over $x$. An index is a global stable class of rational semisimple points
whose localizations are stably conjugate to $x$ at every place of $S$.
Each index is supplied with a representative and semisimple lift upstairs.

Block membership only relates the chosen semisimple orbit to the label's
block. For use at a particular Jordan decomposition one must supply its
representative. The definition does not assert that an arbitrary point
in the block determines that decomposition. On each contributing slice
the label and unipotent coordinate are related by the actual stable germ
correspondence.

## Each summand

The term is zero unless the quotient representative is elliptic over
$F$ and bounded at every place outside $S$. In the other case choose a
quasi-split model of the descendant with the prescribed embedding and
`StableSliceData`. `StableBase.Term.decomposition` verifies the stable
Jordan identity at the supplied coordinate $a$. The coefficient sum
uses each distinct label in the orbit of $a$ under $(C/C^\circ)(F)$
once, divided by $|(C/C^\circ)(F)|$, for $C$ the full quotient
centralizer. The action is through localization. A different global
orbit in the same local orbit is not identified by this construction.

The multiplier `weight` uses the indicator and the ratio of
`tamagawaFactor` for the original component and the preimage of the
neutral centralizer, with explicit choices of maximal torus and cover.
This is the arithmetic expression for (1.7) described in `Weights`.
Comparison with the absolute measure normalization is separate.

## Evaluating the outer sum

`Formula` includes finite support and equality of the ambient stable
elliptic coefficient with the sum. With no matching rational point it
is equivalent to vanishing. For nonempty $S$ and simply connected
derived group of the quotient, `stableFibre_subsingleton` and
`semisimpleCentralizer` reduce the sum to its value at any given lift.
The zero indicator again gives vanishing. For a nonzero indicator the
full centralizer is connected, so the global orbit normalization reduces
to one stable coefficient, giving the form of (1.9) for the identity
extension. The calculation does not establish the ambient equality or
a uniqueness result for disconnected centralizers.
