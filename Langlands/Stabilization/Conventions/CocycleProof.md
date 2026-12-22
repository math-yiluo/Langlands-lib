# Changing the prescribed cocycle

`twistingCocycle` proves `TwistingCocycleStatement` by central coboundary calculations in the matrix L-group. The conventions are those of Arthur, §3.2, pp. 130–131, and Mœglin–Waldspurger, I.1.5, pp. 8–9 and VI.1.1, p. 591, as described in `CocycleStatement`.

Suppose $z$ and $u$ witness that $b$ and $c$ differ from $a$ by central coboundaries. Then $uz^{-1}$ witnesses the change from $b$ to $c$. In `change_prescription` the conjugate of $z^{-1}$ by a lift of a Weil element belongs to the dual group because the projection of this conjugate is the identity. This permits the commutation with $uz^{-1}$ needed to cancel the two coboundaries. Taking $u=1$ reverses the comparison.

For the conjugation cocycle $c(w)=a(w)z\,w(z)^{-1}$ of a datum, `central_adjustment` uses $z^{-1}\widetilde s\widehat\theta^{-1}$ as the element in Arthur's equation. Commuting $a(w)^{-1}$ through this element and applying the conjugation equation leaves $a(w)^{-1}z^{-1}c(w)g z=g$ for $(g,w)$ in the endoscopic subgroup. The Weil component stays fixed.

Both equivalences keep the underlying data unchanged. Only the proofs of the cocycle and cohomology conditions need replacement, so proof irrelevance gives the inverse identities. The equivalence witnesses between data are preserved definitionally. In the global case the calculation is carried out separately along each Weil map. Pullback preserves the dual center, so the adjusted element at each place uses a multiplier in the original center.
