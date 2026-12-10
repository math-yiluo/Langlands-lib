# Intertwining for induction in stages on a finite central cover

Bernstein and Krötz use an induced quotient in the parabolic reduction of
*Smooth Fréchet Globalizations of Harish-Chandra Modules*, §11.3. The
intertwining identity for the map of normalized sections comes from the
translated restriction to the Levi. At an ambient point \(g\) and a Levi
point \(l\), restricting the left translate by \(a\) evaluates the source
section at \(a^{-1}(gl)=(a^{-1}g)l\). Applying the Levi map to these equal
restrictions gives `refinedLeviInducedMap_leftTranslate`.

To pass to the compact picture, choose a normalized realization of the
source compact vector at the refinement of parameter zero. Translation by
an element of the lifted maximal compact commutes with restriction to that
compact group. The realizations of the two compact images therefore agree
there by the section identity. This gives `refinedLeviCompactIntertwiner`,
whose underlying linear map is `refinedLeviCompactMap`.
