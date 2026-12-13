# Twisted conjugacy and the relative Gram class

Use two algebra conjugators $W,V$ such that $Wy=b\sigma(W)$ and
$Vz=b'\sigma(V)$, writing centralizer units by their images in the
algebra. Suppose their left Grams are $d,e$ in the fixed subalgebra.
Assume that any twisted conjugator $h$ gives a centralizer element
$p=WhV^{-1}$. The lemma `commute_of_norm_conjugator` explains this
hypothesis when $W,V$ conjugate the two ordered norms to a common element.

For $Wh=pV$, the twisted conjugacy equation on underlying units becomes
$p/\sigma(p)=b/b'$. On multipliers the same equation holds with $p$
replaced by the multiplier $c$ of $h$. Computing the Gram of $Wh=pV$
shows that $h$ is a similitude of multiplier $c$ exactly when
$N(p)/c=d/e$. Conversely a pair $(p,c)$ satisfying the three equations
gives a similitude with underlying unit $W^{-1}pV$. This proves
`twisted_gram_equivalent_iff` for any group model with the stated
projections. It is the twisted counterpart of the change of Gram in
`SimilitudeGramConjugacy`.

The comparison preserves any additional predicate on the transported unit $WhV^{-1}$ and multiplier $c$, since the constructions identify these entries individually.
