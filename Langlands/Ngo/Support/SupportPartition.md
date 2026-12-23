# Perverse cohomology grouped by support

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.3 (pp. 115–116), uses the set of degrees in which a given support occurs. Section 7.6.2 (p. 126) groups constituents of perverse cohomology according to these supports. `SupportPartitionStatement` gives the simultaneous decomposition needed for this step, including its application to a retract such as a character summand.

Let $X$ be of finite type over a finite field or its algebraic closure, with $\ell$ invertible. Suppose $C$ is a retract of $A$ in the bounded constructible category, and assume `SplitPerverseDegrees` for $A$. This condition splits the subobject inclusion and the simple quotient map whenever a simple quotient of a subobject in a perverse degree is given.

`occurringSupports` consists of all $Z$ for which `supportOccurrences` for $C$ is nonempty. This set is finite. In every degree $n$ there is a partition of ${}^pH^n(C)$ by retracts $B_{Z,n}$ indexed by this same set. Their projectors are orthogonal and sum to the identity. Each $B_{Z,n}$ is a finite sum of simple objects of exact closed support $Z$ (`ExactSupportSum`). It is nonzero precisely when $n$ belongs to the occurrence set of $Z$ for $C$, equivalently when it has a simple subquotient with support $Z$. Empty sums are allowed.

The finite-length argument of `SplitLengthStatement` applies to the perverse retracts. Boundedness leaves only finitely many degrees with nonzero constituents. Taking finite biproducts over the fibres of the support function then gives the partition. The statement concerns the perverse objects and their retracts. Compatibility with actions requires a separate argument.
