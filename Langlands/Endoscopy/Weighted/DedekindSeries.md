# Uniqueness of expansions after extending coefficients

Let $Q$ be a maximal ideal of a Dedekind domain $A$ with finite residue field $l$. Fix a `DedekindExpansion` at $Q$ with parameter $t$, and a field embedding $j:l\to L$. The expansion `baseChange` applies $j$ to the coefficients. It is the unique ring map $A\to L[[X]]$ sending $t$ to $X$ with the specified reduction $A\to l\to L$.

Indeed $t\in Q$ by reduction, and $t\notin Q^2$ since every product of two elements of $Q$ expands to a multiple of $X^2$. Factor $(t)=QJ$ and choose $b\in J$ outside $Q$. For $q=|l|$ and $x\in A$, write $y=x-x^q$. Then $y\in Q$ and $yb=ta$ for some $a\in A$.

Let $f,g$ be the two expansions to compare. Reduction gives agreement modulo $X$. Given agreement on all elements modulo $X^m$ with $m\ge1$, the identity
$$
(f(y)-g(y)) f(b)=X(f(a)-g(a))-g(y)(f(b)-g(b))
$$
gives agreement on $y$ modulo $X^{m+1}$ since $f(b)$ is a unit and $X$ divides $g(y)$. Also $f(x)^q-g(x)^q=(f(x)-g(x))^q$ vanishes modulo $X^{m+1}$ as $q\ge2$. Adding yields the induction step for $x$. Equality now follows coefficient by coefficient. The same power argument alone shows that the image of a finite subfield consists of constant series.

For an endomorphism of $A$ fixing $t$ and an endomorphism of $L$ intertwining the residue maps, the two composites into $L[[X]]$ agree by uniqueness. This supplies the coefficientwise action needed to compare deck transformations with residue field Frobenius.
