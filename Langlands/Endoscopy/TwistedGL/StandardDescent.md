# Arthur's extension through the standard projection

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.4,
pp. 18–19, define the action \(\theta_A\) using the Whittaker-normalized
action \(\theta_W\) on the standard module. The deduction following
Theorem 3.4.2 on pp. 70–71 compares operators after precomposition
with the projection of Lemma 3.3.1.

`StandardDescentStatement` isolates this deduction for complex
representations \(I,\pi\) of a group \(G\). Let \(\theta\) be an
automorphism of \(G\), and suppose a Whittaker twist \(T\) of \(I\)
has been specified, with \(T^2=1\). The hypothesis `IsStandardProjection`
on \(q:I\to\pi\) includes surjectivity, the irreducible head property
and the assertion that \(q\) spans the space of intertwiners.

`IsArthurDescent` requires a linear automorphism \(A\) of the space of
\(\pi\) to satisfy
\[
  A^2=1,\qquad A\pi(g)=\pi(\theta(g))A,\qquad
  Ar=rT\quad\text{for every }r\in\operatorname{Hom}_G(I,\pi).
\]
The statement asserts existence and uniqueness of such an \(A\).
For any function \(D\) on the space of \(\pi\) it also asserts
\[
  Dq=qT \quad\Longleftrightarrow\quad D=A
\]
as functions. Thus the single projection suffices to check equality
with the action characterized using all intertwiners.

This specializes the quotient principle in `ArthurExtensionStatement`
to an irreducible head. The auxiliary equivalence between \(\pi\) and
its twist can be recovered because \(qT\) is an irreducible quotient
map to \(\pi\circ\theta\). The construction of the Whittaker twist and
verification of the induced operator diagram are separate inputs to the
application of the equality test.
