# Oriented sections on the split axes

Fix an elliptic lift satisfying `IsEllipticLift` and a degree equality $s.\mathrm{NO}=2(m+1)$. Write $e$ for an integral exponent in chamber coordinates. Let $W_e$ denote `weilAction (ofWeights e).corrected` and $M$ denote `fullMatrix` in those coordinates.

`fullMatrix_composed` identifies the matrix of the section composed from `ofWeights e` with $W_e$. In each coordinate, `pairCoordinates_action` computes the shifted first scale as $(z/\bar z)^{e_i}$ for $w=zj^a$. The formula `corrected_ofWeights` gives this same scale for the normalized action. The second scale is its inverse, and the axes are exchanged for $a=1$.

Likewise, the restriction of the elliptic lift to the dual torus is `axisDiagonal` after reordering by `chamberOrder`. The homomorphism `dualSigns` includes the independent plane signs into this torus and then into the dual group. Its matrix is `signElement (chamberSigns hn u)` for the given signs $u$, which proves injectivity by reading diagonal entries. `signGroup_image` sends the centralizer of that dual element onto `signGroup` using injectivity and the image computation for `dualMatrix`.

For an orthogonal section $\varphi$, `oriented_iff_matrix` gives the equivalence
\[
  \mathrm{OrientedSpectrum}(\varphi,e)\quad\Longleftrightarrow\quad
  \exists A\in\mathrm{SO}(J),\quad
  A M(\varphi.\mathrm{toFull}(w))=W_e(w)A\quad\text{for all }w.
\]
Indeed, `factors_iff_full` expresses the factorization by an intertwiner from the dual group. Its image under the matrix action ranges over precisely the proper isometries of $J$. Finally, `oriented_signs` uses the same conjugator to transport all plane signs back to the dual centralizer of $\varphi$. This inclusion uses no regularity hypothesis on $e$.
