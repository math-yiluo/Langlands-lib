# Scalar action on a packet with repeated labels

This deduction concerns the passage from the distributional to the scalar local intertwining relation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, §1.10. The hypotheses here include an action descending to the component quotient. They differ from the multiplicity-free hypotheses of [the trace argument](TraceScalar.md).

`DescentTests` combines [operator comparisons](OperatorTests.md) with the [identity-parabolic geometry](IdentityParabolic.md). `DescentTests.relations` proves both endoscopic character relations, the distributional intertwining relation, the even orthogonal action, constancy of the pairing on each label and the scalar intertwining relation at the given key. Multiplicities of labels are allowed. The comparisons include finite splittings and operator descent at every presentation.

## From eigenvectors to every copy

Suppose a representation splits as a finite sum of irreducible models. Let $T$ act by $z_k$ on the $k$th inclusion, with $z_k$ depending only on the irreducible class. For any intertwining map from the $j$th model, expand its image by the projections and inclusions. The projection onto any inequivalent model vanishes by irreducibility. Every surviving term has eigenvalue $z_j$. This proves `Summands.scalar_on_copies` without a uniqueness assumption on the summands.

## Application to the operator model

The identity presentation gives `WholeModel`, hence the comparisons give the distributional relations and a pairing constant over each label. For each presentation descend the operators, then use the [component marking](ComponentInduction.md). Its action trace agrees with the target distribution by the intertwining relation and lifting of component classes. Packet determination identifies the marked occurrences with the table occurrences, preserving labels and characters. Their restrictions are the prescribed residual characters.

In `Models.acts` fix a residual occurrence. Use the eigenvector splitting for that occurrence, which can differ from the original splitting. At a given word the eigenvalue on each inclusion is the sign of its matched occurrence, so equal labels give equal eigenvalues. Applying `scalar_on_copies` proves the formula for all intertwining maps. The original splitting still witnesses realization of the counts shared by the residual class.
