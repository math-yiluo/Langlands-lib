# The identity double coset and twists of induced characters

Let \(H\) be a finite-index subgroup of \(G\) and \(N\) a normal
subgroup of \(G\) contained in \(H\). Let \(\chi\) be a complex
character of \(H\) whose restriction to \(N\) has stabilizer exactly
\(H\) under conjugation by \(G\). For a character \(\eta\) of \(G\)
trivial on \(N\), `InducedCharacterTwistStabilityStatement` says that
an equivalence between \(\operatorname{Ind}_H^G\chi\) and its twist
by \(\eta\) implies \(\eta|_H=1\).

Harris's proof of Lemma 4.7 uses condition (4.12) to separate the
nonidentity Mackey double cosets in the self-pair of an induced
character (`harris-1998-local-langlands`, p. 204). The same separation
applies to the pair with the twist because \(\eta|_N=1\).

`twist_trivial_on_inducingSubgroup_of_equiv` proves the implication in
the equivariant-function model of finite-index induction. The vector
supported on \(H\) with value \(1\) at the identity has \(H\)-weight
\(\chi\). Its image under the intertwining equivalence retains the
weight \(\chi|_N\) as a vector in the untwisted model, because \(\eta\)
is trivial on \(N\). At a point \(x\) where the image is nonzero,
equivariance on the left identifies this weight with
\(n\mapsto\chi(xnx^{-1})\). Exactness then forces \(x\in H\).
This leaves only the identity double coset. The image is nonzero and
its values on \(H\) are determined by its value at the identity, so
that value is nonzero. Evaluating the \(H\)-weight equation there
gives \(\chi(h)\eta(h)=\chi(h)\) for every \(h\in H\).
