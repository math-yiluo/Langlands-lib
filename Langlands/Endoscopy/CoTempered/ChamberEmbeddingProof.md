# Recovering the common embedding

`MainDiagram.chamberEmbedding` proves `ChamberEmbeddingStatement`. This
is a criterion for the two inclusions compared in Step 3 of Theorem 6.5.1
of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, pp. 115–116.

Write $i$ and $i'$ for the two image inclusions transported to induced
section spaces. Evaluation at $1$ on the source of $i$ is surjective.
Choose a linear right inverse $s$ and set $A(v)=i(sv)(1)$. For any
section $f$, the difference $f-s(f(1))$ has the same value at $1$ as
the zero section on the other side. The matching condition and linearity
give $i(f)(1)=A(f(1))$. Applying the condition to $s(h(1))$ and $h$
gives $i'(h)(1)=A(h(1))$. Translation gives both identities at every
group element.

Slice the refined section $i(sv)$ along the maximal Levi $L$ at $1$.
The resulting section $j(v)$ belongs to the normalized induction inside
$L$. At $\ell\in L$, the inverse half modulus in the slice cancels the
half modulus in the transformation law of $sv$. Thus
$j(v)(\ell)=A(\pi(\ell)v)$, which proves equivariance and gives
$j(v)(1)=A(v)$.

To prove injectivity, take $v\in\ker j$ and lift it by evaluation to a
section induced from $\ker j$. Map that section into the induction of
$\pi$. Its image under $i$ vanishes pointwise by the formula just
proved, so injectivity of $i$ forces the section and hence $v$ to
vanish. For uniqueness, evaluation surjectivity fixes $j(v)(1)$ on
every vector, and equivariance fixes $j(v)(\ell)$ everywhere. Conversely,
the two pointwise identities at $1$ give the matching condition directly.
