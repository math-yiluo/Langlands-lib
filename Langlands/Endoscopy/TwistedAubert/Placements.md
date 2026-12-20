# Counting signed placements

The computation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §4.3,
pp. 86–88, uses an ordered list of $m$ disjoint nonempty subsets of
$r$ paired columns and a sign on their union. `Placement r m` encodes
this list by the function on the pairs. A pair takes the value `none` if
left in the central row, or `some (j,b)` if used in row pair $j$ with
orientation $b$. Each row pair has to be used. The unpaired columns,
forced to be central in the fixed configurations, carry no choices here.

`Placement.count` is the cardinality $c(r,m)$ in $\mathbb C$. Choosing a
witness for each row gives an injection into the column pairs, so the
count vanishes when $m>r$. There is one placement for $m=0$.

The proof of `count_succ` distinguishes two cases when the first column
pair is removed. If every row pair is still used, this column had
$2m+1$ possible values. Otherwise its row pair is determined by the
missing row, and removing that row leaves a placement into $m-1$ rows.
There are $2m$ choices for the removed row and sign. The proof constructs
a bijection by reinserting the first column and skipping the removed row
in the second case. Thus for $m>0$,

$$c(r+1,m)=(2m+1)c(r,m)+2m\,c(r,m-1).$$

Summation through $n$ with weights $(-1)^m$ gives the negative of the
previous alternating sum through $n-1$, plus the boundary term
$(-1)^n(2n+1)c(r,n)$. For $n=r+1$ that term vanishes. Induction proves
`Placement.alternating`, namely $\sum_{m=0}^r(-1)^m c(r,m)=(-1)^r$.
This calculation concerns the finite index set. Identifying the terms of
a representation-theoretic trace expansion with this set requires a
separate argument.
