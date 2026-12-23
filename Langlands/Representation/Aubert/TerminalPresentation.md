# Generators and relations of a terminal quotient

Let $D$ be a diagram on subsets of a finite linearly ordered set. A
`Diagram.Presentation` of its terminal quotient in degree $k$ consists of
a surjective linear map $\pi$ from that degree whose kernel is the incoming
image, taken to be zero when $k=0$. The carrier of the quotient may live
in a different universe from the summands.

`gen` includes a summand and then applies $\pi$, with zero assigned to
summands outside degree $k$. For every subset $s$ and $x\in D(s)$,
`relation` gives

$$
\sum_{a\notin s}(-1)^{\#\{b\in s:b<a\}}
  \operatorname{gen}_{s\cup\{a\}}(D(s\subseteq s\cup\{a\})x)=0.
$$

`hom_ext` and `exists_desc` show that specifying a linear map out of the
quotient amounts to giving maps on these generators supported in degree
$k$ satisfying these relations. This is an internal consequence of
`degreeDifferential_single` in `General.FaceDifferential`. Expand a vector
as the sum of its coordinates, apply the single-coordinate formula and
factor the resulting map through the surjection using the kernel equality.
For $k=0$ the kernel condition alone gives the descent. This presentation
allows comparison of terminal quotients for differently indexed cut
diagrams without a choice of splittings of incoming images.
