# Endoscopy for the Levi spaces of one triplet

`LeviEndoscopyStatement` combines the passage to a Levi triplet and the
construction of the associated endoscopic products in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue I*, I.3.2–3,
pp. 58–61. It uses the norm correspondence of I.1.7–10. The field has
characteristic zero. The continuous map from the topological group $W$
to the absolute Galois group has dense image and satisfies
`FiniteWeilDescent`.

One ambient matrix chart works for every rational Levi space. For each
such space the conclusion provides an adapted pinning and, for any Levi
pinning, a Levi chart and the induced triplet. `LeviChart.Products`
compares arbitrary representatives of the two cohomology classes and
gives the central fiber count as the absolute determinant of $1$ minus
the rotation on the quotient of the real fixed flat by `t.removed`.
See `LeviProducts` for the quotient and the equivalence relation counted.

Fix any representative $a$ of the ambient class. For **every** Levi
datum $D$ with the resulting reference cocycle, `RationalProducts`
supplies a central normalization, all products in the Weil-fixed
central coset, and the elliptic extension assertion. The condition
`ProductAt D z E` prescribes the parameter $zD.s$, the actual ambient
cocycle and the product of the connected dual centralizer with the
extension of $D$.

Every such product at a central $z$ has `LeviChart.SpaceProduct`. This
realizes the two quasi-split groups with a standard Levi inclusion and
compatible dual models. A Levi matrix norm exists, and every choice on
these models extends to an ambient norm with a compatible embedding of
the induced endoscopic spaces. The rational comparison at each fixed
Levi point is `LeviNorm.Correspondence`. In particular, passage of
matching pairs to the ambient group requires ambient strong regularity.
The converse uses rational conjugation into the Levi, with a normalizer
conclusion under `CentralSplitStabilizer`. Relevance passes separately.
