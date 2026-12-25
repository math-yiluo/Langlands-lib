# Descent along a local orbit lift

`invariantBound` proves `InvariantBoundStatement`. Let $q$ be the projection
`translationProjection j` of $G$ to the spectrum of the degree-zero ring. If
two points $g,h$ of $G$ on a test scheme have the same image under $r$, the
hypothesis of the statement puts $hg^{-1}$ in the image of $j$, and the
left-fibre criterion `translationProjection_left_fibers` then gives
$q(g)=q(h)$.

The private lemma `descend_projection` carries out the descent. Write
$i:\operatorname{Spec}A\to\operatorname{Spec}B$ for the map induced by
$B\subset A$, $p:U\to\operatorname{Spec}B$ for the flat, surjective cover
locally of finite presentation, and $u$ for the local lift, so that
$r\circ u=z\circ p$. Two maps to $U$ that agree after $p$ have the same image
under $r\circ u$, hence the same image under $q\circ u$. Since $p$ is an
effective epimorphism of schemes, `HomogeneousQuotientComparison.desc`
descends $q\circ u$ to a map $d$ on $\operatorname{Spec}B$ with
$d\circ p=q\circ u$. On the fibre product
$V=\operatorname{Spec}A\times_{\operatorname{Spec}B}U$, with projections $a$
and $b$, the points $x\circ a$ and $u\circ b$ have the same image under $r$,
because $r\circ x=z\circ i$. Hence
$q\circ x\circ a=q\circ u\circ b=d\circ i\circ a$. The projection $a$ is a
base change of $p$ and therefore an epimorphism, so $q\circ x=d\circ i$.

The private lemma `values_of_projection` translates this equality into
algebra. The affine spectrum functor `algSpec R` is fully faithful, so $d$
comes from an algebra map $g$ from the degree-zero ring to $B$, and the
equality says that the evaluation map of $x$ restricted to the degree-zero
ring equals $g$ followed by the inclusion $B\to A$. Every degree-zero
function therefore takes a value in $B$ at $x$.
