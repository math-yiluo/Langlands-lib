# Change of frame for the comparison

For an action $b$ on $Z$, let $\chi:Z\to C$ be invariant and let
$\epsilon$ be a section. Write $I$ for the stabilizer and
$J=\epsilon^* I$. Given $f:\chi^*J\to I$, `sectionAt` evaluates $f$
at a test point $x$ and a group element fixing $\epsilon(\chi(x))$.
It uses the stabilizer lift and the pullback defining $J$ and returns
the ambient group element.

`SectionFunctorialityStatement` concerns a conjugation-equivariant $f$
extending the transport isomorphism over an open containing the section
orbit. It assumes a separated group, flat $J$, and a quasi-compact,
schematically dominant section orbit map. If a group endomorphism
$\alpha$ and a map $v:Z\to Z$ intertwine the action and $v$ commutes
with $\epsilon\chi$, then $\alpha(g)$ fixes $\epsilon(\chi(v(x)))$ and
$$f_{v(x)}(\alpha(g))=\alpha(f_x(g))$$
on all tests. This is the compatibility needed to change a pinning
frame in the construction of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §2.1, Lemma 2.1.1. The formulation allows general
endomorphisms preserving the action and retraction.
