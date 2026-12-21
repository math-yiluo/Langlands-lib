# Classical frames over the bottom field of a p-adic closure

`PadicBaseFrameStatement` identifies the base fields in the lift calculation and the local factors of the p-adic case of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The real and complex cases are separate.

Let $F$ be the coefficient field of the rational group and $F_0$ the bottom intermediate field of its chosen algebraic closure, written `(baseExtension F).field`. The frame uses a splitting field $K$ with an $F$-algebra structure. `PadicClassical.baseAlgebra` gives $K$ the $F_0$-algebra structure obtained by composing the canonical isomorphism $F_0\to F$ with $F\to K$.

A frame realizing the signed Levi over $F$ also realizes it over $F_0$. For every split central cocharacter the two evaluation maps agree under `baseFieldUnitsEquiv`. In particular they have the same value at $-1$. The signed GL occurrence test is equivalent in the two presentations, and every lift correction over $F$ gives one over $F_0$ with precisely the same cocharacter and `LiftProduct`. The group, the three lifts and the inducing representation remain fixed throughout.
