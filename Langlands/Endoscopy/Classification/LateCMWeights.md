# Variation of CM weights in the selected complex coordinates

`LateCMWeightsStatement` interprets the archimedean freedom of `LateCMExtensionStatement` for the general position requirement of Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Proposition 8.3.1(ii)(a), p. 237.

Suppose that \(\chi\) is a conjugate-inverse Hecke character of a CM field and that the infinite component of \(\chi'\) is that of \(\chi\) multiplied by \(\prod_t (z_t/\overline{z_t})^{k_t}\), with integer powers in the selected completion coordinates. At a complex place \(v\), any presentations of these two characters by `ComplexCharacterData` have radial exponent zero. The angular weight for \(\chi'\) is the weight for \(\chi\) plus \(2k_v\).

Positive real inputs are fixed by conjugation and have angular ratio one, forcing trivial radial characters. On the unit circle the ratio is the square of the coordinate. Thus a power of the ratio contributes twice its exponent to the weight.
