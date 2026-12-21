# Filtration on a Lie algebra over the ground field

`Langlands.Endoscopy.Tempered.RelativeWeightsStatement` is an algebraic lemma
for the nilpotent orbital terms in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. In the unitary application the matrices have entries
in a quadratic extension, whereas the Lie algebra and its trace pairing are
defined over the ground field.

Let $E/F$ be an extension of characteristic zero fields, $I$ a finite index
set with decidable equality, and $L$ an $F$-subspace of $I$-square matrices
over $E$ closed under commutators. Suppose $t:E\to F$ is linear over $F$ and
$B(z,y)=t(\operatorname{tr}(zy))$ separates the first argument on $L$.
Take $x,h,f\in L$ with $x$ nilpotent and
$[x,f]=h$, $[h,x]=2x$, $[h,f]=-2f$.

The eigenspaces $W_j$ of $h$ for integer weights $j$ give an independent
family spanning $E^I$. Let $R_k$ consist of the elements of $L$ sending
$\sum_{j\ge a}W_j$ into $\sum_{j\ge a+k}W_j$ for each integer $a$.
Then $x\in R_2$, and $R_k$ is the left annihilator of $R_{1-k}$ for $B$.
For $k>0$ every element of $R_k$ is $[x,y]$ for some $y\in R_{k-2}$.
