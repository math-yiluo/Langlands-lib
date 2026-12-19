# Components via the connected model

Write $P_M(K)$ for the geometric Picard group of a model $M$, with multiplication supplied by `TwistedTorsorStatement` and topology from the given presentation. For $J\to N\to G$ as in `NeronComponentsStatement`, the proof first transfers discreteness from $P_G(K)$ to $P_N(K)$, then computes the kernel of $P_J(K)\to P_N(K)$.

## Discreteness of the intermediate group

`IndSchemePresentation.geometricT1` shows that singletons are closed for a presentation with finite type stages. Test the complement of a singleton on every stage. Where the point occurs, its representative $\operatorname{Spec} K\to X_n$ is a closed immersion. A rational point with the same underlying point equals that representative by `ext_of_apply_closedPoint_eq`. Conversely, injectivity of the stage map identifies any representative of the given class with this one. Thus the complement is cut out by the open complement of the closed image. On the remaining stages the whole stage works.

By `neutralCosets`, extension from $N$ to $G$ has kernel equal to the image of the finite rational component quotient of the closed fibre of $G$. The map is continuous by `geometricContinuity` and the target is discrete by hypothesis, so this finite kernel is open. Removing all its points except the identity removes a closed set by the preceding argument for $N$. The identity is therefore open, and continuous translations from `picardTranslations` give discreteness of $P_N(K)$.

## Identifying the identity component

The homomorphism $p:P_J(K)\to P_N(K)$ from `picardExtension` is continuous by naturality. By `extendClass_ofLoop` it acts on loop representatives through $J\to N$. Hence `IsLoopMap.surjective` gives surjectivity using `fieldCosetComparison` and the generic isomorphism. Discreteness of $P_N(K)$ makes $\ker p$ open.

Smooth base change of the relative identity component gives connectedness of the closed fibre of $N$. Thus `positiveImage` makes $\ker p$ preirreducible, hence preconnected. It contains the identity, so lies in the identity component. Conversely, translations on $P_J(K)$ are continuous, so the open subgroup $\ker p$ is closed as well and contains the identity component. The open preconnected kernel criterion in `componentGroup_spec` gives the unique isomorphism $\pi_0 P_J(K)\simeq P_N(K)$ carrying the component of each $z$ to $p(z)$. This proves `neronComponents`.
