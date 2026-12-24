# Evaluation over the geometric adèles

The map `evaluate` is the evaluation in `adelicEvaluation` before dividing
by diagonal geometric points. It sends an idèle of a finite extension
$E/F$ through the inverse of `numberFieldAdeleTensorEquiv`, evaluates an
$E$-cocharacter of $T$ over $E\otimes_F\mathbb A_F$, and extends the
first tensor factor to $\overline F$. For each cocharacter this is a
group homomorphism. For a split torus over $E$, `evaluate_add` gives
additivity in the cocharacter using `AdelicLocalization.cocharacterValue_add`.

For $E/F$ Galois, `evaluate_conjugate` identifies the effect of an
absolute Galois element on the result with that of its restriction to
$E$ on both inputs. First, `AdeleGalois.ringEquiv_eq_adeleEquiv`
identifies arithmetic transport of adèles with the automorphism of the
first tensor factor. This gives `tensorUnit_smul` on units. Next,
`AdelicLocalization.cocharacterValue_semilinear` transports the evaluation
over the finite field extension. Finally, restriction commutes with the
embedding of $E$ into $\overline F$, so the two composites of tensor
maps agree on pure tensors. Functoriality of affine points gives the
claimed equality over the geometric adèles.
