# A common reduction on the local disc

For a local field $F$, a finite unramified quotient $\pi$ of the absolute Galois group, and a homomorphism $\rho$ out of the quotient, `LocalModel.DiscFrame` records two sections of a right torsor on $\operatorname{Spec}\mathcal O_F$. Its generic section $q$ over the separable closure satisfies $\sigma^*q=q\cdot\rho(\pi(\sigma))$. The second section is over a field extension of the residue field. `exists_frame` packages `LocalModel.exists_unramifiedTorsor` with both sections.

`DiscFrame.change` transports both sections by an equivariant map with structure homomorphism $f$. Naturality and equivariance make the new Galois action $f\circ\rho$. The special section remains defined over the original extension.

For an endoscopic `PointedDatum`, `DiscReduction.nonempty` applies this construction to the action $\rho_\kappa$ itself. The reduction gives a `TorsorDatum` and an associated endoscopic outer torsor by induction along `kappaOG` and `kappaOH`. The generic frames of `ambient` and `endoscopic` are the images of a single frame under the two induction units. The first action is the prescribed ambient action by `PointedDatum.overG`, and the second is the endoscopic action by its definition.

This is a derived construction for relating the unramified actions of a pointed datum to the simultaneous twists in Ngô's ordinary local comparison. It uses the torsor induction of `Langlands.Ngo.Endoscopy.InductionProof` and the unramified torsor construction in `Langlands.Endoscopy.Weighted.LocalModelTorsor`.
