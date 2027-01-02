# Comparing a normalizing lift with a pinned lift

`matrixNormalizer` proves `MatrixNormalizerStatement`. Conjugation by
$(g,w)$ preserves the kernel of projection of the ambient extension to the
Weil group. Since $g$ also normalizes $B$, it preserves the intersection of
this kernel with the centralizer of $B$. By hypothesis the intersection is
the image of the conjugated torus embedding $J$.

Write $X=R(x)$ and $\sigma'=X\sigma(w)X^{-1}$. The pinned Weil action
shows that $\sigma'$ acts on $J$ by the star action $b$. Conjugating the lift
by $(X^{-1},1)$ exhibits $g(\sigma')^{-1}$ as $XR(y)X^{-1}$ for an element
$y$ of the connected dual group. This quotient normalizes the image of $J$.
Faithfulness of the representation implies that $y$ normalizes the original
pinned torus. The description of its action in
`Langlands.Ngo.Endoscopy.NormalizerProof` therefore gives a Weyl element
$v$. The action of $g$ in the coordinates $J$ is $vb$.

Conjugating $g$ by the endoscopic element multiplies it on the left by a
value of the central cocycle. On $J$ that factor has trivial conjugation
action, so the actions of the endoscopic element and $g$ commute. Injectivity
of $J$ and faithfulness of the dual action give commutation between the
inverse pinned twist and $vb$. The pinned twist commutes with $b$. Cancelling
$b$ and inverting the twist give the assertion.
