# Compact types and nonvanishing of twisted traces

In X.5.3(ii)–(v), pp. 1207–1208 of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, several
finiteness conditions depend on a finite set of compact types. The
compact groups in these conditions are different.

* `AdelicTwist.infiniteCompact` embeds \(K_\infty\) in the adelic group.
* `AdelicLevels.full` uses \(K_\infty\) and the specified subgroups
  \(K_p\) at all finite places.
* `AdelicLevels.displayed` restricts the latter product to \(K_\infty\)
  and the finite places listed in `V`, imposing identity coordinates at
  the remaining places.
* `displayedFinite` is the whole group at the listed finite places,
  embedded with identity coordinates elsewhere. A finite level there
  can be specified by a compact open subgroup of this group.

For an inclusion \(j:C\to G(\mathbb A_F)\), `TestTypes` allows a finite
collection on each side, encoded by two finite-dimensional continuous
representations of \(C\). A finite list can be encoded by its direct
sum. `Contains` requires the test to belong to each of the two spans of
intertwiner images in the function space. The actions are
\[
  L(k)h(x)=h(j(k)^{-1}x),\qquad R(k)h(x)=h(xj(k)).
\]
These formulas use the group coordinate \(h(x)=f(x\delta)\) of
`AdelicCharacter`. Right translation by \(j(k)\) in that coordinate
corresponds to right translation by \(\theta^{-1}(j(k))\) on the twisted
space.

`TraceOnTypes` means that some test in the prescribed spans has nonzero
twisted character. In X.5.3(iii) the occurrence of an infinite type in
the ordinary representation and trace nonvanishing at a finite level
appear separately. `HasInfiniteType` asks for a nonzero intertwiner into
the restriction of the representation to \(K_\infty\). `TraceAtLevel`
asks for a test with nonzero twisted character that is bi-invariant
under the chosen open subgroup of `displayedFinite`. Compactness of this
open subgroup is imposed when quantifying over levels.
