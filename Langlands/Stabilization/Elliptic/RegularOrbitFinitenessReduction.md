# Reduction of the regular elliptic orbit statement to four inputs

This module proves `regularOrbitFiniteness_of_inputs`: the four statements

* `RegularAdelicOrbitClosedStatement` (`Langlands/Stabilization/Elliptic/RegularAdelicOrbitClosed.lean`): conjugacy classes in $G(\mathbb A_F)$ of points of the locus are closed;
* `StrongClassCompactFinitenessStatement` (`Langlands/Stabilization/Elliptic/StrongClassCompactFiniteness.lean`): finitely many strongly regular elliptic stable classes have geometric adelic class meeting a compact set;
* `AdelicClassCompactFinitenessStatement` (`Langlands/Stabilization/Elliptic/AdelicClassCompactFiniteness.lean`): over one such class, finitely many adelic conjugacy classes meet a compact set;
* `LocallyFromAdelicLocusStatement` (`Langlands/Stabilization/Elliptic/LocallyFromAdelicLocus.lean`): local conjugacy at every place implies membership in the geometric adelic class;

imply `RegularOrbitFinitenessStatement` (`Langlands/Stabilization/Elliptic/RegularOrbitFiniteness.lean`). The source of the four inputs is Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), Proposition 7.1, Corollary 7.3 and Proposition 8.2 (printed pp. 385–391); the paired pages of the input modules give the locations. The deductions below are elementary.

## The proof

Fix the data of `RegularOrbitFinitenessStatement`: $F$, $J$, $G$ with $G$ affine and locally of finite type, `e : InnerIdentification J G`, and the reductivity hypotheses.

**Forward half of the class criterion.** `InnerIdentification.locallyFrom_of_mem_adelicLocus` needs no hypothesis on the groups. Membership $x \in$ `adelicLocus F G (e.image z)` says that the images of $x$ under $\mathbb A_F \to \mathbb A_F \otimes_F \bar F$ and of $\psi(\gamma_0)$ under $\bar F \to \mathbb A_F \otimes_F \bar F$ are conjugate (`ConjClasses.mk_eq_mk_iff_isConj`). For a place $v$, an algebraically closed $K$ and $F$-algebra maps $j : F_v \to K$, $i : \bar F \to K$, let $\varphi : \mathbb A_F \otimes_F \bar F \to K$ be `Algebra.TensorProduct.lift` of $j \circ \mathrm{pr}_v$ and $i$. Applying the group homomorphism `Lie.affineMap G φ` preserves conjugacy (`MonoidHom.map_isConj`), and `Lie.affineMap_comp` with `Algebra.TensorProduct.lift_comp_includeLeft` and `lift_comp_includeRight` identifies the two images with those in `LocallyFrom`. The converse half is `LocallyFromAdelicLocusStatement`.

**Finiteness of pairs.** A pair $(z, a)$ with $a$ an adelic class above `e.image z` containing $x \in C$ has $x$ in `adelicLocus F G (e.image z)`, since the geometric adelic class of $x$ is that of $a$, which is the image of `e.image z` (the property of `a`). So the set of pairs lies in the dependent product (`Set.sigma`) of the finite set of `StrongClassCompactFinitenessStatement` with the finite sets of `AdelicClassCompactFinitenessStatement`, and is finite (`Set.Finite.sigma`).

**Properness.** `range_twistedConj_id` identifies the range of $g \mapsto g^{-1} y g$ (`twistedConj (MonoidHom.id _) g y`) with $\{x : y \text{ is conjugate to } x\}$. By `RegularAdelicOrbitClosedStatement` this set is closed. $G(\mathbb A_F)$ is a Hausdorff, locally compact, second countable (hence $\sigma$-compact) topological group (`Langlands/Global/AdelicGroupPointTopology.lean`, `Langlands/Global/AdelicGroupPolish.lean`), so `isClosedEmbedding_twistedOrbitFunction_id` (`Langlands/TraceFormula/TwistedOrbitClosedEmbedding.lean`) shows that the descended orbit map `twistedOrbitFunction (MonoidHom.id _) y id` from $G_y(\mathbb A_F)\backslash G(\mathbb A_F)$ is a closed embedding. Inverse images of compact sets under a closed embedding are compact.

**Integrability.** For `m : RegularOrbitalMeasures` and $y$ in the locus, the quotient measure `m.quotient y` is regular by the `regular` field of `IsCompatible`, hence finite on compact sets. The descended integrand of $f$ equals $f$ composed with the closed embedding above (checked on representatives of the quotient). It is continuous, and has compact support by `HasCompactSupport.comp_isClosedEmbedding`, so it is integrable (`Continuous.integrable_of_hasCompactSupport`).
