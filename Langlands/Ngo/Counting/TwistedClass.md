# Torsion class of a twisted point

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.9–12,
pp. 138–140, attaches a class to a twisted point of a quotient by a
commutative group. `Langlands.Ngo.Counting.TwistedClassStatement`
isolates the two elementwise hypotheses for this construction.

Let an abelian group \(P\) act on a set \(M\), with automorphisms
\(\sigma\) of \(P\) and \(\tau\) of \(M\) satisfying
\(\tau(hm)=\sigma(h)\tau(m)\). Suppose every \(m\) has a positive
period under \(\tau\) and every element of its stabilizer has finite
order. Over a finite field the period comes from a field of definition
of the point. The stabilizer condition is motivated by the finite type
stabilizers in §8.1.9. An element of such a stabilizer over the algebraic
closure belongs to the finite group of points over some finite extension.

The statement gives an arrow-invariant class \(\mathrm{cl}(m,p)=[p]\)
in the torsion subgroup \(T\) of \(P_\sigma\). Indeed, iterating
\(p\tau(m)=m\) through a period \(n\) puts
\(p\sigma(p)\cdots\sigma^{n-1}(p)\) in the stabilizer. Its class is
\([p]^n\), which explains why torsion suffices. The change of twist
under an arrow preserves \([p]\).

For a field \(K\) and character \(\kappa:T\to K^\times\), `classWeight`
evaluates \(\kappa\) at this class. The second conclusion says that
every extension \(\chi:P_\sigma\to K^\times\) pulls back to an invariant
character on \(P\) whose `twistWeight` equals `classWeight`. Thus the
weight on objects is independent of the extension. This file states
these conclusions. Existence of extensions and interpretation of \(T\)
by continuous cohomology are separate questions.
