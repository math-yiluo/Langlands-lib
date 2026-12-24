# Adelic lift of a local Tate cochain

Let $E/F$ be a finite Galois splitting field of $T$ in $\overline F$.
For an inclusion $d:H\hookrightarrow\operatorname{Gal}(E/F)$, take an
idèle-valued two-cocycle $z$ of $H$ and a cocharacter $x$ over $E$ of
zero $H$-norm. The cochain `adelicLift` applies the coset product in
[AdelicTorusTransfer](AdelicTorusTransfer.md) to the evaluation in
[AdelicTorusEvaluation](AdelicTorusEvaluation.md), pulled back to the
absolute Galois group. By equivariance of evaluation, the transfer law
gives the cocycle identity before dividing by diagonal points. Local
constancy follows from that of restriction to $E$.

Suppose the class of $z$ in idèle classes agrees with the restriction
of the arithmetic fundamental class, as witnessed by a normalized
one-cochain and a global representative. The theorem `adelicLift_value`
verifies `HasAdelicTorusValue` for the image of the lift modulo diagonal
points. In detail, `Representatives.lift` gives a cohomologous global
representative and an idèle lift of it. The total norm of $x$ vanishes
by `Representatives.norm_zero`. Now `Representatives.eval_lift` computes
the global cochain as the coset product. Reduction modulo diagonal points
commutes with the product and gives exactly `adelicTateCochain`. The
prescribed value is thus the fixed dual character applied to the
extension of $x$ to the geometric cocharacter lattice.
