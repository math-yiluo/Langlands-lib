# Lie image for the split-first chamber

For a cuspidal presentation with the prescribed split part,
`cuspidalMap_range` computes the image of the composite Lie map from the
Borel step in the zero Levi followed by real induction. It is the sum of
the complex Cartan and the root spaces in `splitFirst`. The cuspidal
setting is that of D. Vogan, *Representations of Real Reductive Lie Groups*
(1981), Definition 6.6.11 and Lemma 6.6.12, printed pp. 418–419. This
calculation gives the Lie image on the cuspidal side of the comparison in
Theorem 6.6.15, printed pp. 420–421.

The proof uses the internal descriptions of the two nilradicals.
`imaginaryPositive` selects imaginary roots of positive compact degree.
By `VoganImaginaryLift`, a local coroot maps to a coroot of the extended
root. Compact projection fixes both the local vector and its image. The
compact weight evaluation is a positive multiple of the compact degree by
`compactWeight_coroot`. Therefore the parabolic roots of the Borel extend
precisely to `imaginaryPositive`. Transporting their weight spaces in both
directions proves `borelNilradical_map`.

`cuspidalRadical` adds this image to the complexified real nilradical.
The latter accounts for all roots of positive split degree, and imaginary
roots have exactly split degree zero among roots. Hence the sum corresponds
to the union forming `splitFirst`.

To prove the full range assertion, subtract the embedded zero-Levi
projection from a real parabolic vector. Testing the difference on zero-Levi,
split and nilpotent vectors puts it in the Cartan plus the real nilradical
complexified. On the pullback, the projected vector belongs to the Borel,
so it contributes only Cartan and Borel nilradical directions. Conversely,
the Cartan source lifts compact directions, split and real nilpotent vectors
have zero projection, and the section lifts the Borel nilradical.
