# A CM model for the regular virtual field

Let $M=K[\gamma]$ in the division algebra and let $g$ denote the generator given by the rational similitude. For elliptic $\gamma$, `virtualFieldCM` proves that $M$ is CM. It is totally complex since it contains $K$, and `virtualReferenceConjugation` supplies a single element representing the conjugate of each element in every embedding.

For any chosen isomorphism of the complex field with the algebraic closure of the $p$-adics, `nonempty_virtualCMModel` uses `VirtualReferenceConditions` to construct a `VirtualCMModel` for $g$. It consists of a CM type and integral model with the following arithmetic data.

* A positive power satisfies $g^s=\pi t$ with $\pi$ integral, $\pi\bar\pi=p^{rs}$ and $t$ a unit at every prime above $p$. One integer prime to $p$ clears the denominators of both $t$ and its inverse.
* The residue field has size $p^b$. For some $d>0$ the action of $\pi^{bd}$ on the special fibre equals the $(rsd)$-th power of its field Frobenius.

The proof uses `virtualReferencePower` for the first assertion. The involution in its formula agrees with CM conjugation by injectivity of a complex embedding. The auxiliary matching norm in the rational conditions yields a cyclic norm in $M$ via `virtualRegularFieldNorm`. Uniqueness of the rational algebra structure identifies the scalar actions used to form tensor products. The theorem `exists_cmType_of_cyclic` then gives the normalized valuations for a CM type. Applying `CM.nonempty_trait` and `CMTypeTrait.exists_frobenius_power` produces the model and the identity inside its special action. This constructs a model from the rational data. Identifying its geometric fibre with a given abelian variety up to isogeny requires a further comparison.
