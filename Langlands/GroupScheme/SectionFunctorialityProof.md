# Frame compatibility by schematic density

`sectionFunctoriality` proves `SectionFunctorialityStatement`, a change
of frame law for the comparison in Ngô §2.1, Lemma 2.1.1. Let $J$ be
the stabilizer of the section $\epsilon$. Write $r=\epsilon\circ\chi$ and let $f_x(g)$ denote `sectionAt` applied to
an element $g$ fixing $r(x)$. Suppose $v$ commutes with $r$ and
$v(tx)=\alpha(t)v(x)$ for a group endomorphism $\alpha$.
`SectionFunctoriality.fixed` shows that $\alpha(g)$ fixes $r(v(x))$.
The identity to prove is
$$
 f_{v(x)}(\alpha(g))=\alpha(f_x(g)).
$$

`sectionAt_eq_eval` expresses the value on a group element using
any point of the total space of $J$ with that element and the
correct parameter. Its uniqueness follows from the pullback defining
$J$. This gives `sectionAt_naturality` and `sectionAt_fixed`.
`sectionAt_conjugate` evaluates the comparison at a translate of the
section using conjugation equivariance and its value at the section.

Suppose the test point $x:T\to Z$ is flat. Pull the section orbit
map back along $x$. The pulled back point is a translate of its
section value. Intertwining the actions and preserving the retraction
show that its image under $v$ is also a translate, with translating
element obtained by applying $\alpha$. If $t$ takes $r(x)$ to $x$
after pullback, the two sides there are
$\alpha(t)\alpha(g)\alpha(t)^{-1}$ and $\alpha(tgt^{-1})$.
They agree because $\alpha$ is a homomorphism. Quasi-compact schematic
dominance persists under flat pullback, so separatedness of the group
gives equality over $T$.

Finally, `sectionFunctoriality` applies this argument to the universal point
of $\chi^*J$, flat over $Z$ by flatness of $J$ over $C$. A point and
an element fixing the corresponding section define a test point of
this family. Naturality gives the formula on the original test, with
no flatness assumption on that test.
