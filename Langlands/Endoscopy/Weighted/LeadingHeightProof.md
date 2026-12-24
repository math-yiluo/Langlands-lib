# Invariance of the height difference: proof

This module proves `HeightDifferenceInvariantStatement` from
`Langlands.Endoscopy.Weighted.LeadingHeight` as the theorem
`heightDifferenceInvariant`. For a parabolic pair \((Q,Q')\) carried by
\(\psi:G'\to G\), with Levi map \(L'\to L\), the height difference
\[
  H_Q(\psi(g')h)-H_{Q'}(g')\circ\mathrm{res}
\]
does not change when \(g'\) is replaced by \(bg'\) with \(b\in Q'(F)\). This is
the compatibility of heights used by Waldspurger, *Endoscopie et changement de
caractéristique : intégrales orbitales pondérées*, Ann. Inst. Fourier 59
(2009), §6.9, p. 1808 (formula (16) and the decomposition
\(g'=r'u'g''\)).

## Steps of the Lean proof

1. `LocalParabolic.height_parabolic_mul`: for a chart \(D\) with parabolic
   \(P\), a rational point \(b\in P(F)\) and \(g\in G(F)\),
   \[
     H_D(p(b)\,g)=\mathrm{val}_M(\mathrm{retract}(b))+H_D(g).
   \]
   Write \(g=p(a)k\) with \(k\) integral, using the covering field of the
   chart. Then \(p(b)g=p(ba)k\), and `LocalParabolic.height_eq` computes both
   heights from the Levi components of \(a\) and \(ba\). The valuation height
   is additive because `rationalCharacterValuation` is a homomorphism. This
   generalizes `LocalParabolic.height_mul`, which treats \(b\) in the Levi.

2. `ParabolicPair.retract_comp_character`: the two Levi projections
   \(Q'.P\to L\), namely `parabolic ≫ Q.retract` and `Q'.retract ≫ levi`,
   agree after composing with every rational character of \(L\). Both
   composites agree on the Levi \(L'\) of \(Q'\), by `map_levi` and the two
   `retract_spec` identities. A morphism from a parabolic to the split torus
   \(\mathbb G_m\) is determined by its restriction to a Levi factor
   (`hom_eq_to_splitTorus_of_levi`, applied to the unipotent radical given by
   `IsRationalLeviSubgroup.exists_unipotentRadical_retraction`). The proof of
   `LocalParabolic.retract_comp_character` in
   `Langlands.Endoscopy.Weighted.LocalVerticesProof` uses the same argument.

3. `ParabolicPair.valuationHeight_retract`: consequently the Levi component of
   \(\mathrm{parabolic}(b)\) through \(Q\) has the valuation height of the Levi
   component of \(b\) through \(Q'\), restricted along `characterRestrict levi`.
   The proof rewrites the right side with `valuationHeight_map`. It then
   compares the two valuations character by character through
   `rationalCharacterValuation_characterRestrict` and step 2.

4. `heightDifferenceInvariant`: `map_parabolic` gives
   \(\psi(p'(b))=p(\mathrm{parabolic}(b))\), so
   \(\psi(bg')h=p(\mathrm{parabolic}(b))\,(\psi(g')h)\). Step 1 for \(Q\) and
   for \(Q'\) adds \(\mathrm{val}_L(\mathrm{retract}_Q(\mathrm{parabolic}(b)))\) to the
   first height and \(\mathrm{val}_{L'}(\mathrm{retract}_{Q'}(b))\circ\mathrm{res}\) to the
   second. By step 3 these two terms are equal and cancel in the
   difference.

The hypothesis that \(G'\) is connected reductive is not used.
