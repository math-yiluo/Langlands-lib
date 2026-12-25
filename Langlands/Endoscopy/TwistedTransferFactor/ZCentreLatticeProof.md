# Proof of extension over a splitting field

`Langlands.Endoscopy.TwistedTransferFactor.zCentreLattice` proves `ZCentreLatticeStatement`. The key point is to split an integral inclusion even when the old dual centre has a finite component group.

## The geometric lattice

Take the maximal torus $T$ and derived cover used to define $\pi_1(H_1)$. Any two representatives of the scheme-theoretic derived subgroup are isomorphic, so the derived subgroup in this choice is simply connected. The covering central isogeny is therefore an isomorphism. Its composite with the derived inclusion is a closed immersion. Pullback and base change give a closed inclusion $f:T_{\rm sc}\to T$ of split tori over the separable closure.

The lemma `CentreLattice.split_retraction` uses the natural diagonalizable presentations of both split tori. The restriction of characters $q:X^*(T)\to X^*(T_{\rm sc})$ induces a closed immersion of diagonalizable groups and hence is surjective. Its target is free, so the identity lifts to a section. Applying the contravariant diagonalizable group construction and transporting back through the presentations gives a retraction $r$ of $f$.

The composite on cocharacters, first with $r$ and then with $f$, projects onto the coroot image. Its kernel complements that image, so the quotient is isomorphic to a submodule of a finite free integer module. Over the integers this is free. The finite generation of the quotient also follows from `Choice.atChoice_finite`.

## Extension

Apply the projective lifting property of this free quotient to $p_*$ and the given surjection onto $\pi_1(H)$. For the resulting lift $l$, evaluation of the pulled-back character at $x$ is evaluation of the original character at $l(x)$. This proves continuity in the induced topologies. The asserted composition of dual maps follows by precomposition with the equality $ql=p_*$.
