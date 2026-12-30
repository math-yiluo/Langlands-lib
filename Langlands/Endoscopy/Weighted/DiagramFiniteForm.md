# Pinning the finite Galois form in a diagram

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2, p. 148, introduces the quasi-split group $\bar H$ from its pinned dual with Galois action. Its torus enters the cocharacter comparison of §5.3, p. 151. This module gives a general finite Galois construction for that step, following the descent argument in `Langlands.Stabilization.Elliptic.QuasiSplitRealization.PinnedDescent` and retaining the descended torus.

For a reduced based root datum $D$ and an action $\psi$ of $\operatorname{Gal}(K/F)$ by based automorphisms, `DiagramFiniteForm D ψ` records a quasi-split group over $F$, pinning data over $K$ and an equivalence $e$ from $D$ to the resulting datum. The equivalence carries the given simple roots to the simple roots of the pinning. At this stage it satisfies both identities
$$
e\circ\psi(\sigma)=\sigma_{\rm ord}\circ e
                   =\sigma_{\rm star}\circ e.
$$

For a finite Galois extension, `ofAction` transports the action to the split Chevalley pinning with `splitOuterEquiv`. Effective Galois descent of the pinned group and its torus gives the group, the torus inclusion and the root comparison. Composing the inverse split comparison with this last comparison gives $e$. The formula for the ordinary action follows from `galoisAction_eq_conjAut`, and `starAction_intertwine` gives the star formula.

For a finite Galois subextension of the separable closure, `lift` keeps the group over $F$ and obtains geometric pinning data by `StarActionFiniteStage.exists_lift`. Composing its base-preserving comparison with $e$ gives a comparison intertwining the geometric star action with the inflation of $\psi$. The lift asserts only the star comparison.
