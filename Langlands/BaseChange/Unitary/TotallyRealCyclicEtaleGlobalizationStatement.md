# Totally real cyclic globalization with finite étale prescriptions

Let \(k\) be a totally real number field, \(S\) a finite set of finite places, and \(l\) a positive integer. At each \(v\in S\) prescribe a finite product of unramified field extensions of \(k_v\) with an action of a cyclic group of order \(l\) in the sense of `IsCyclicAlgebra`. The generator is part of the prescription.

The hypothesis `HasFreeGrunwaldWangPlace` concerns levels \(r\ge 3\) with \(2^r\mid l\) for which \(k(\mu_{2^r})\) has degree four and the fields at all earlier levels have degree at most two. If the set of dyadic places \(v\) where \(k_v(\mu_{2^r})\) has degree four is nonempty at such a level, it must have a member outside \(S\).

The statement gives a cyclic extension \(L/k\) of degree \(l\) and a generator \(g\) with the prescribed completion tensors. The isomorphism at a finite place carries the prescribed generator to \(1\otimes g\). A field prescription gives a unique place above \(v\) with unramified completion of degree \(l\). At every infinite place the tensor splits into \(l\) copies of the completion, with \(g\) acting by cyclic shift.

This is a form of Grunwald–Wang with prescribed embeddings of local decomposition groups into the cyclic group of order \(l\). Artin and Tate, *Class Field Theory* (2009), Chapter X, §1, Theorem 1, pp. 74–75, describes the exceptional dyadic set using the local degree of the first biquadratic cyclotomic extension. Chapter X, §2, pp. 76–80, especially Theorem 5, gives the character prescription. The free-place hypothesis leaves the exceptional case with a nonempty dyadic set outside the theorem's obstruction, and an empty set makes the exceptional product trivial. Trivial characters at infinity prescribe splitting there. An auxiliary odd place with an unramified character of order \(l\) forces the exact global degree. The local character into the cyclic group specifies the generator action on all factors of the completion tensor.

The Lean statement is `Langlands.BaseChange.Unitary.TotallyRealCyclicEtaleGlobalizationStatement`.
