# Adelic image of a distinguished finite rigid class

`finiteAdelicComparison` proves the finite-index comparison used in
T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations* (2018), §3.5, proof of Proposition 3.5.2
before Lemma 3.5.3.

Fix an admissible index $i$, a distinguished class $x$ and a family $W$
of canonical local extensions. The claim in the degree-two adelic
quotient at $i$ is
$$
x.\mathrm{adelicImage}=W.\mathrm{adelicLevel}(\iota,i).
$$
The proof applies `finiteAdelicComparison_of_local`. For a representative
of $x$, finite localization gives a continuous comparison cochain $b_v$
at every place $v$ with the projected factor set of $W_v$. The Shapiro
cocycle restricts to this local factor set after localization and
projection. Embedding $b_v$ in the first torus gives the first component
of a local change. Its image under the isogeny is trivial, so the second
component can be taken to be $1$. This verifies both equations of
`AdelicLevel.LocalChange`.

Degree-two detection for the adelic resolution now gives the equality
at $i$. This is where one uses the injectivity in Kottwitz and Shelstad,
*Foundations of twisted endoscopy* (1999), Lemma C.1.B. The comparison
at a single index imposes no compatibility between changes at different
indices.
