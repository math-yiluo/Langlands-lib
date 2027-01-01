# Proof of the geometric contracted product construction

`centralProduct` proves `CentralProductStatement`. Fix an arbitrary
origin $e$ in $E$. If $f=z e$, assign to a representative $(g,f)$ the
coordinate $g ξ(z)$. The multiplication law for the torsor action gives
the displacement of $w f$ as $w z$. Thus the coordinate descends to the
quotient. It inverts $g \mapsto [g,e]$, since moving $ξ(z)$ across the
pair is precisely the defining relation. Applying the coordinate based
at the second entry of the first representative proves that equality
of pairs implies `Balance`. The reverse implication is quotient soundness.

Transfer ordinary left and right multiplication to the quotient in this
chart. In every representative these multiply the group coordinate on
the indicated side. For right multiplication the verification uses that
$ξ(z)$ is central. Injectivity of the left orbit map then identifies the
adjoint automorphism at $[g,f]$ with conjugation by $g$.

For each $σ$ the compatibility hypothesis carries a balanced pair to
another balanced pair, so the diagonal map descends. On representatives
the identity and composition laws follow from those on the two factors.
The inverse is the diagonal map for $σ^{-1}$. Multiplicativity of $ρ_σ$
gives compatibility with the two actions. Finally, compare the coordinate
at $e$ of the image of $[g,e]$ with its original coordinate $g$ to obtain
the exact fixed-point criterion.
