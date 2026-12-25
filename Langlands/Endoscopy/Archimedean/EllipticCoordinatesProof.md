# The coordinate homeomorphism

`Langlands.Endoscopy.Archimedean.ellipticCoordinates` proves `EllipticCoordinatesStatement` of `EllipticCoordinates` for the twists of normalized elliptic lifts. The four conditions are those of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.4, p. 433, expressed in the presentation by normalized lifts, phases and twists. The proof uses the separation theorem `ellipticTwistSeparation` of `EllipticTwistSeparationProof`.

## Representatives

The relation $p\sim bq$ for some phase $b$ is an equivalence relation on normalized lifts by the conjugacy and phase laws of `LiftConjugacyProof` (`Conjugate.refl`, `Conjugate.symm`, `Conjugate.trans`, `Conjugate.phase`, `phase_one`, `phase_mul`). Taking one lift over each element of the quotient gives a section indexed by the quotient, a type in the universe required by the statement (`EllipticSection.exists_section`).

For any section, if $a p_i$ and $b p_j$ are conjugate, applying $a^{-1}$ first shows $p_i\sim (ba^{-1})p_j$, hence $i=j$ by separation of representatives. Then essentiality of $p_i$ gives $a=b$ by `Essential.eq_phase` (`EllipticSection.unique_rep`). In particular the row and phase used to evaluate a lift are unique.

## Determination by restriction

`PW.entire_ext_imaginary` uses the complex line
\[
  \ell(z)=w+(z-1)\operatorname{Re} w.
\]
For $z=ir$ with $r$ real, $\ell(z)$ is purely imaginary. The compositions with two entire functions agreeing on the imaginary subspace therefore agree at the points $ir$, $r\ne0$, which accumulate at zero. The one-variable identity theorem gives equality at $z=1$, hence at the arbitrary point $w$. Every row of a Paley–Wiener family is entire (`EllipticSection.differentiable_row`). Applying the identity theorem to each row gives uniqueness of the entire family from its values at the representatives (`EllipticSection.Matches.unique`).

## Passage between the formulas

Given the four conditions and $p\sim b p_i$, the twist separation theorem gives conjugacy of $(ap)_z$ and $((ba)p_i)_z$. Conjugacy invariance, phase homogeneity and the representative values give the formula `Matches`. Uniqueness of the family was shown above (`EllipticSection.conditions_iff`).

Conversely, suppose `Matches` holds. If two twisted lifts $(ap)_z$ and $(bq)_t$ are conjugate, twist separation recovers $z=t$ and conjugacy of $ap$ and $bq$. Writing $p\sim c p_i$ and $q\sim d p_j$, uniqueness of the row and phase gives $i=j$ and $ca=db$, hence equal values. Phase homogeneity follows by multiplication. The entire function for increments at $(ap)_z$ is $w\mapsto ca\,F_i(z+w)$, using differentiability of each Paley–Wiener row. At a representative with phase one, `Matches` restricts to the required row (`EllipticSection.Matches.conditions`).

## Continuity

For each normalized lift choose its row $i$ and phase $b$. The map adjoining the values to $F$ has coordinates given by the continuous evaluation maps `PW.Data.eval` multiplied by fixed scalars. Thus it is continuous into the product and into the graph. The values are determined by $F$, so equality of the first components implies equality in the graph (`EllipticSection.graph_ext`). This proves linearity and the inverse identities using only first components. The inverse is the continuous first projection (`EllipticSection.hasCoordinates`). This part does not use the height.
