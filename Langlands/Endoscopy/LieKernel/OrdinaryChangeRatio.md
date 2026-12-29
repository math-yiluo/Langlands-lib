# Computing the scalar on a transported relative value

Consider two compatible triples of Fourier data $(P,R,Q)$ and $(P',R',Q')$ on $(G,S,H)$. Assume connected reductivity and the kernel change and Weil root change statements. Let $\tau,\sigma$ be any linear equivalences on the Lie algebras of $G,H$ satisfying the respective character pairing equations in `OrdinaryChangeStatement`.

Under `C.CarriesRoots`, `relativeValue_change` constructs, for a diagram at $(y,x)$, a diagram at $(\sigma y,\tau x)$ multiplying every relative value against a fixed second diagram by

\[
 q=\frac{\gamma_{P'}\gamma_Q}{\gamma_P\gamma_{Q'}}.
\]

All four factors are nonzero by `gamma_ne_zero`. Choose the corresponding change map for $S$ by the kernel change statement. `exists_transport_coordinates` provides regular new points and coordinates on the original tori. The new coordinates from $G,H$ agree on the target torus by injectivity of its Lie map. `chart_change` for $S$ gives new a-data $A'$ on that torus and the norm one property of the original Cartan index.

For any original choice with a-data $A$, `Diagram.transport_choice` keeps $s_T$ and multiplies the splitting value by the product of norm signs of $A'/A$ over the difference $L\setminus M$, where $L$ is the full $S$ root set and $M$ the subset coming from $H$. To compute this product, write $s,t$ for the products on $L,M$ and $r,r'$ for the two Cartan indices at the original target point. Apply `chart_change_on_target` on both sides, using `Diagram.roots_iff` and `ImageAt.roots_iff` respectively. This gives

\[
 \gamma_{P'}r=\gamma_P r's,\qquad \gamma_{Q'}r=\gamma_Q r't.
\]

Both root sets are Galois stable. By `NormSigns.product_sdiff` the product over the difference times $t$ equals $s$. Thus `ratio_of_common_indices` identifies the multiplier with $q$. `Diagram.relativeValue_transport` carries this change of the first splitting term to the whole relative value.

Finally `delta_change` assumes the ordinary geometry, `OrdinaryRationalImagesStatement` and `RelativeValueUniqueStatement`. At any image pair, a diagram supplies the rational target needed by the rational images statement. It gives `C.CarriesRoots` for this context. `delta_eq_of_relativeValue_transport` now proves preservation of the image relation in the forward direction and the change of $\Delta$ by the same $q$.
