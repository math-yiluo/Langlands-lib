# Proof of topological exactness on dual centres

`Langlands.Endoscopy.TwistedTransferFactor.zCentreExact` proves `ZCentreExactStatement`. The argument applies the complex character functor to the exact sequence of fundamental groups supplied by `centralTorusFundamentalExactness.zExtension`.

## Quotients and annihilators

For a surjection $q:M\to N$, the image of $D(q)$ consists of the characters trivial on $\ker q$. For the reverse inclusion the proof chooses a right inverse of $q$ as a map of sets and descends a character using triviality on the kernel. The image is closed as the intersection of the closed conditions $\chi(x)=1$ for $x\in\ker q$. Every evaluation on $N$ is recovered by evaluation at a lift in $M$, so this is a topological embedding. In an exact sequence with $\ker q=\operatorname{im} i$ this annihilator is precisely the kernel of $D(i)$.

## The topology of restriction

For $M$ finitely generated, a surjection $\mathbf Z^n\to M$ presents $D(M)$ as a closed subgroup of a finite product of copies of $\mathbf C^\times$. For the free module, evaluation at the basis elements gives the coordinates, with inverse $z\mapsto (x\mapsto\prod_j z_j^{x_j})$. The product formula proves continuity of all evaluations in these coordinates. Hence $D(M)$ is locally compact and $\sigma$-compact. It is Hausdorff and a topological group by pointwise evaluation.

Restriction along an injection $i$ is surjective by `Langlands.Topology.exists_complex_character_extension`, which uses divisibility of $\mathbf C^\times$. The open mapping theorem for a $\sigma$-compact group mapping onto a Hausdorff Baire group makes this continuous surjection open, hence a quotient map. The finite generation required on both sides follows from `Choice.atChoice_finite`.
