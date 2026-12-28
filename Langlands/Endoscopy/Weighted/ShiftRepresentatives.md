# Central shifts for prescribed representatives

`PinningClasses.PinnedLevi.exists_shifts` produces representatives indexed by stable semisimple classes. An application of `OrbitalShifts` can already have a family $y_c$ of ambient automorphisms. This module derives the geometric action required there for such a family. Its source is the class correspondence in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.8, pp. 11–12. Keeping track of the torus fixed by a change of representative ensures that the centralizer used as a Levi in I.3.1(9)–(10), pp. 55–56, is unchanged. This is an internal transport argument for the shifts used in II.4.7–8.

For a morphism $i:A\to G$ from a commutative group scheme, `TorusIntertwiner i x y` gives an automorphism $e$ of $G$ such that $e\circ i=i$ and $e\circ x=y\circ e$. It is enough to have a morphism $i$, with no injectivity assumption. Intertwiners compose and invert. Functoriality of the centralizer shows that $e$ preserves the centralizer of $i$. Naturality of inner automorphisms shows that $e$ commutes with conjugation by $i(t)$.

`CentralTorusShifts.of_intertwiners` uses these facts at the two endpoints of a shift. Suppose $e_c$ intertwines $x_c$ with $y_c$ fixing $i$, and $g$ intertwines $y_{\sigma(a)c}$ with $z_a\circ y_c$ preserving the centralizer. Here $z_a$ is conjugation by the image under $i$ of the given torus point. Then

$$e_c^{-1}\circ g\circ e_{\sigma(a)c}$$

intertwines $x_{\sigma(a)c}$ with $z_a\circ x_c$ preserving the same centralizer. The input specifies the torus and coordinates, coverage of its roots, and fixedness of $i$ by the $y_c$. This ensures the first part of `CentralTorusShifts` holds for the prescribed $x_c$ with those same coordinates.

`ClassTorus.Represents` asks for a source torus parameter whose image represents the given target point up to conjugacy, and an intertwiner from the prescribed action to the ambient action of that torus parameter. `ClassTorus.change` uses `ClassTorus.conjugator` to replace the parameter by any other one with conjugate target image. The conjugator fixes the torus map as a morphism, which gives the extra compatibility with $z_a$.

`PinningClasses.PinnedLevi.geometricAction` assumes `Represents` for one point over each label. It uses `Folding.comparison` in `PinnedLevi.exists_shifts` and `PinnedLevi.lifts`. The first produces a family of parameters with the shift property. The second gives the generator lifts for `ClassTorus.change`. Applying the transport argument gives the shift property for the prescribed family. This retains the hypotheses on the pinnings, folding data, target semisimplicity and continuity of regular function values, the central coordinate diagram, the geometric translation and root coverage. It requires no regularity in the choice of the intertwiners.
