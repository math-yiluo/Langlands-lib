# Character comparison on the shifted torus

`ShiftedClass.TorusPlacement.Twist.Relation.diagram` constructs `OrbitExpansion.CharacterDiagram` for the geometric embedding of `ShiftedTwistedTorus`. This is a derived step in the comparison of orbit multipliers in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4. The construction uses a single covering square and the same coefficients and phase for all three complex pairings.

Let $s$ be a point of the ambient dual torus. `Relation` requires an ambient parameter $\alpha$ giving a cycle $(\alpha,1)$, a cochain $t$, and the identities
\[
 s=\alpha(w)t(w)\widehat\theta(t(w))^{-1}w(s),\qquad
 \widehat q(s)=s_Z.
\]
Here $\widehat q$ is dual to the covering map on the tori and $s_Z$ belongs to the given `WeilTorus`. The character `omega` evaluates the parameter on the abelianization of rational points. Its identification with a separately specified character requires that character to have the given parameter.

`ambient_natural` supplies adjointness for abelianization. `twisted_natural` uses the vanishing of the twisted differential on the lifted stabilizer. Surjectivity on a finite splitting field of the upper torus detects Galois invariance, and `pairing_kernel` identifies the restricted pairing with `descendedTate` under the inflation compatibility of the phase. The fixed lower torus makes dual restriction invariant under the twist. Equivariance gives the Weyl identity, and commutativity of the dual square takes $\widehat q(s)=s_Z$ to the adjoint identity in the diagram.

The construction takes the geometric pinned and Weil tori as inputs. It also requires identification of the Lie orbit character with the Tate character of the restricted $s_Z$. With these hypotheses the methods `CharacterDiagram.restriction` and `CharacterDiagram.weight` apply to the very same embedding.
