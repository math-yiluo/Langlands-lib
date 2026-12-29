# Regular reduction at discriminant order at most one

Let \(G\) be a split pinned reductive group over a field \(k\) in the good
characteristic range of Ngô. Use its adjoint action on the Lie scheme and
a characteristic map \(\chi\) induced by Chevalley restriction. Let \(K/k\)
be any field extension in the same universe and let
\(Y\in\mathfrak g(K[[t]])\) have characteristic \(a\).

`DiscRegularReductionStatement` asserts that if the power series obtained
by evaluating the root discriminant at \(a\) has order at most one, the image
of \(\operatorname{Spec} K[[t]]\) under \(Y\) lies in the regular open.
In particular this includes the reduction modulo \(t\). The order takes
values in the extended natural numbers, so the hypothesis excludes the
zero power series.

This is a derived criterion for the regular locus in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§1.1–1.2 and §1.10.1 (p. 20),
motivated by the nonregular complement in Proposition 3.7.1 (pp. 46–47).
It combines the jump in the dimension of the Lie centralizer with the
order bound for the adjoint characteristic coefficient. Regularity here
refers to the open defined by centralizer dimension. The reduction may
have vanishing discriminant.
