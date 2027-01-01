# The lower character at quadratic finite places

`LateCMBaseStatement` supplies finite restriction data for the negative sign in `LateCMSelectedStatement`. This is a derived arithmetic step toward the unitary globalization in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Proposition 8.3.1(ii)(b), p. 237. It applies to any quadratic extension of number fields.

There is a lower Hecke character whose kernel is the image of the idele-class norm. Every such character has square one and is trivial on norms. At each finite place, if the restriction of an upper character has kernel exactly the local norm image, that restriction equals the corresponding lower component. The lower component is trivial at local degree one. At every unramified place of the extension it is unramified, and at local degree two it takes value one at even valuations and minus one at odd valuations.

The global input is cyclic norm reciprocity. The parity formula comes from comparing its local kernel with the even-degree Weil subgroup via `LateInertStatement` and the geometric projection. This gives the required formula on all the inert auxiliary primes at once. Existence of a prescribed upper character at the distinguished place and control of the infinite components are separate issues.
