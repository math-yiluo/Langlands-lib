# Opposite embeddings on the parameter side

For a symmetric root in the character construction of Mœglin–Waldspurger
I.2.2, let $L$ be the root field and $\tau$ its sign involution.
Write $P$ for the complex units indexed by embeddings of $L$. The Weil
group permutes the coordinates through its projection to Galois. Write
$\bar x_i=x_{i\tau}$ and put

$$
 A=\{x\in P\mid \bar x=x\},\qquad
 T=\{x\in P\mid \bar x=x^{-1}\}.
$$

The two sequences `normSequence` and `quotientSequence` have projections
$x\mapsto x\bar x$ onto $A$ and $x\mapsto x/\bar x$ onto $T$ with
kernels $T$ and $A$ respectively. Both have multiplicative sections
keeping the negative coordinates and setting the positive ones to one.
The section identities follow by evaluating at each member of an
opposite pair. The retraction to the first kernel thus keeps the positive
coordinates, as required to evaluate the root character on a chosen
positive half.

At a positive embedding $i$, either section defect on $x$ has value
$1$ if $w^{-1}i$ is positive and $x_{w^{-1}i}$ otherwise. This follows
by evaluating the ratio of the translated section and the section
of the translate. `pairs_ext` shows that these positive coordinates
suffice to identify elements of $A$.
