# Real K-triplets and their central classes

In I.1.11 p. 16 of *Stabilisation de la formule des traces tordue*, vol. 1,
Mœglin and Waldspurger use one class in $H^1(W_{\mathbb R},Z(\widehat G))$
after identifying the pinned objects of all components of a real twisted
K-space. `KTriplet` records this class in the coordinates of a chosen
component $i$ with pinning $p$. Its underlying [K-space](KSpace.md) includes
the frame, the compatible maps of spaces and the parametrization of the
fixed part of the projected simply connected cohomology. The
[real triplet](Triplet.md) at $i$ uses exactly the automorphism of its
rational chart and imposes finite order on its pinned image.

`KTripletStatement` gives the following interpretation of the single class.

* Every real triplet occurs. Equality of the real group schemes and
  heterogeneous equality of the pinnings and triplets preserve all the
  prescribed data, including the original class.
* There is a unique family of multiplicative equivalences between the
  [Weil class groups](CentralClass.md) acting on representatives by the
  specified formula. For the [pinned comparison](KPinned.md) from $i$ to $j$,
  the map on coweights goes from $Y_j$ to $Y_i$. For every continuous cocycle
  $a$ at $i$ the image has a continuous representative $b$ with
  $b(w)(y)=a(w)(e^\vee y)$ for that coweight map $e^\vee$. This includes the
  finite part of the dual center.
* Identity comparisons act trivially and composition through any intermediate
  pinned component gives the direct comparison. This includes changes of
  pinning at a single component.
* At each pinned component there is a unique real triplet having the given
  chart automorphism and the transported class.

These are derived consequences of the identification in I.1.11 and existence
of [real K-spaces](RealKExistence.md). The statement concerns the Weil class.
It does not assert a construction of the associated local characters.
