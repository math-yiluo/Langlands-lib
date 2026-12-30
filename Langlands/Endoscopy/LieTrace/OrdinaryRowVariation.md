# Variation of the ordinary factor over rational classes

Fix affine, locally finite type group schemes $G,H$ over a field $F$, a separable closure $K$, and an ordinary context with ambient and quasi-split group both $G$. Assume that its twist on points is the identity. An ordinary diagram $d$ at $(y,x)$ has an auxiliary rational point $z$ and a lift $h$ in the simply connected cover of the derived group. Write $g$ for the image of $h$ in $G(K)$.

`OrdinaryContext.Diagram.transporter` uses $g^{-1}$ as a transporter from $z$ to $x$. Indeed the diagram identifies the two centralizer tori by conjugation by $g$ and carries the toral Lie element at $x$ to that at $z$. Applying the differential after base change gives $\operatorname{Ad}(g)x=z$ in `lift_smul`. With `IsGalois F K`, `endpoint_transporter` recovers $x$ by injectivity of base change. If a locally constant cocycle in the inverse image torus of $Z_G(z)$ maps to $h\sigma(h)^{-1}$ in the cover, `lift_class` identifies its projection in torus cohomology with the class invariant of this transporter. The sign follows from the equality

$$g\sigma(g)^{-1}=(g^{-1})^{-1}\sigma(g^{-1}).$$

Now let $F$ be a nonarchimedean local field with `IsGalois F K`. Suppose `OrdinaryGeometry` holds, the twisting cochain is trivial and `CarriesRoots` holds. Let $r$ be a fixed dual point on the target torus of $d$ realizing the adjusted point there. Take a choice of representatives and a torus class isomorphism satisfying `IsTorusClassMap`. For any rational class $i$ based at $z$ whose representative has endpoint in the rational orbit of $x$, `OrdinaryGeometry.variation` proves

$$\Delta(y,x)=\operatorname{classWeight}_{z}(r^{-1},i)\,\Delta(y,z).$$

`RelativeValue.transport` permits the use of $d$ and the identity diagram at its target. `RelativeValue.absolute` expresses the ratio using the two splitting terms and the two lift pairings. The identity lift has trivial class, and `FactorChoice.I_eq` cancels the splitting terms on the common target. By `FactorChoice.restriction_eq` and naturality of the torus pairing, the remaining denominator pairs $r$ with the projected lift class. The orbit condition and `lift_class` identify this class with the invariant of $i$. Inverting the pairing gives the displayed weight. Support gives the nonvanishing needed to multiply back by the base value. This argument leaves the value at $(y,z)$ undetermined.
