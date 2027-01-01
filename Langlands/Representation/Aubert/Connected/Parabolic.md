# Parabolic functors on a fixed support stratum

Fix a connected reductive group over a nonarchimedean local field, a maximal split torus and a generic cocharacter. Write $t$ for a natural number. The categories here implement the support decomposition used in Cheng–Kaletha, *The Aubert and Bernstein involutions for disconnected groups*, arXiv:2607.10660v1, proof of Proposition 3.8.3, pp. 42–43. The particular indexing by root subsets and the restrictions in Levi coordinates are internal constructions.

`Index i ν t` consists of the finite subsets $K$ of the simple relative roots with $|K|=t$. It is finite by `finite_simpleRoot`. Distinct associated Levis retain separate coordinates. In particular $t=0$ gives the empty subset as its unique index. For $t$ exceeding the number of simple roots there are no indices.

`LeviRank` is `Rank` at $t$ for the standard Levi scheme associated to $K$, in its induced torus and cocharacter chart. The equivalence `faceLeviRootEquiv` identifies its simple roots with $K$, so `levi_card` gives full support size on this Levi. `LeviFamily` is the dependent product of these categories.

`induction`, `oppositeInduction`, `jacquet` and `oppositeJacquet` are the restrictions of the normalized functors in `Connected.FiniteParabolic`. For induction the two finite-rank results of `Twisted.RankMateIso` give closure. For Jacquet restriction use `rationalStandardJacquet_rank` and `rationalOppositeJacquet_rank`. The four inclusion equalities compare the whole functors, including their maps on morphisms, after forgetting the rank condition.

Fully faithful restriction along these inclusions gives `frobenius` and `oppositeFrobenius`. In each case the Jacquet functor is left adjoint to induction for the same parabolic. `secondOf` and `oppositeSecondOf` transport a supplied finite-length adjunction in the other direction, with induction on the left and Jacquet restriction for the opposite parabolic on the right. Each construction produces an adjunction with natural unit and counit.
