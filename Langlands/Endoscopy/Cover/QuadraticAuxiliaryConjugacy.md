# Dual conjugacy of elliptic auxiliary embeddings

For a topological group $W$ and an open subgroup $U$ of index two,
write $A$ for the action of $W$ on the dual induced torus
$(\mathbf C^\times)^2$ by permutation of the two factors. Let $j_r$
be the auxiliary embedding defined by an auxiliary cocycle $r$.
`auxiliaryEmbedding_conjugate_iff` says that $j_{r'}$ is the conjugate
of $j_r$ by a specified $p$ in that torus exactly when
$$
r'(w) A(w)p=p\,r(w)\qquad(w\in W).
$$
Indeed, evaluation on the pinning section gives this equation. Conversely
every element of the source has a matrix coordinate of the form
$\operatorname{torus}(z)n(w)$. The factor `dualHilbert z` commutes
with $p$, so the equation suffices on the whole group.

For the quadratic relative group `Relative d u`, let $J$ be its chosen
odd lift and $\eta_r$ the character `auxiliaryCharacter hr`.
`relativeAuxiliary_conjugate_iff` reduces the equation to
$$
\eta_{r'}=\eta_r,\qquad r'(J)_1=(p_1/p_2) r(J)_1 .
$$
The action is trivial on the even subgroup and swaps the coordinates at
$J$. For sufficiency the proof reconstructs both cocycles using
`inducedTwistAt_character`. On the odd coset it uses
$(p_1/p_2,p_2/p_1)(p_2,p_1)=p$.

Over a proper nontrivially normed field of characteristic zero with
nonsquare $d$ and `LocalClasses d`, `weilMu_eq_iff_conjugate` identifies
equality of the genuine comparison characters with conjugacy of embeddings
by some $p$. One may take $p=(r'(J)_1/r(J)_1,1)$.
`normalizedAuxiliaryCocycle` selects the representative with first
odd coordinate one for each genuine character of the pullback cover.
Its uniqueness follows by applying `auxiliaryCocycleGenuineEquiv`.
The normalization depends on the chosen lift.

This calculation specializes the change of auxiliary embedding in
Langlands–Shelstad, *On the definition of transfer factors*, §§2.6 and
3.5, and the character comparison in Kaletha, *Covers of reductive
groups and functoriality*, §4.5, Proposition 4.5.1 and Remark 4.5.2.
The coordinate formulas follow from the induced torus model for the
elliptic endoscopy of $\mathrm{SL}_2$.
