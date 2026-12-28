# Relative phases of ordinary Lie algebra transfer factors

`OrdinaryPhaseStatement` derives the bound for ordinary graph weights in
the Lie algebra transfer step of AGIKMS, *Local Intertwining Relations and
Co-tempered A-packets of Classical Groups*, Appendix D.3. The derivation
uses the relative normalization in `OrdinaryGeometry` and the finite cup
product definition of the torus pairing.

Let \(F\) be a nonarchimedean local field with separable closure \(K\), and
let the ordinary data \(D\) satisfy `OrdinaryGeometry C D` for the ordinary
context \(C\). For any two matching pairs \((y,x),(y',x')\), there is a
rational number \(q\) with
\[
  \frac{\Delta(y,x)}{\Delta(y',x')}=\exp(2\pi i q).
\]
There is a real \(M\ge 0\) bounding the absolute value of \(\Delta\)
everywhere, with equality at every matching pair. The relative
normalization leaves the common absolute size on nonempty support
unspecified.
