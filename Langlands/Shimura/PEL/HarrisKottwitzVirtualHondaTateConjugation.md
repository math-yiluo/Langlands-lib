# Complex conjugation on the field of an elliptic similitude

`KottwitzPointCount.VirtualReferenceConjugationStatement` concerns central
simple unitary data with Harris signature charts and a division algebra
\(A\) over the CM centre \(K\). Let \(g\) be the underlying unit of a
rational similitude \(\gamma\). If \(\gamma\) is elliptic at infinity,
then for every complex embedding \(\tau\) of \(K[g]\) and every element
\(x\) of this field the restricted involution satisfies
\[
  \tau(x^*)=\overline{\tau(x)}.
\]
Here `similitudeSubfieldField` equips the generated algebra with its field
structure and `similitudeSubfieldInvolution` restricts the involution of
\(A\). The chart hypothesis lets one read ellipticity via matrix spectra.

This is the archimedean part of the first condition on roots in R. Kottwitz,
*Points on some Shimura varieties over finite fields*, JAMS 5 (1992), proof
of Lemma 18.1, printed p. 438, expressed on the generated field. Equality
of the squared absolute values with the multiplier, together with
\(gg^*=c(\gamma)\), gives conjugation on the generator. Conjugation on
\(K\) then determines it on the whole field.

Source `kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
