# Galois stability of the image of an admissible isomorphism

This module proves `admissibleImageGaloisStable : AdmissibleImageGaloisStableStatement`. The statement is the first of the five steps in `Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferSteps`, which split the existence half of the assignment in Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b), printed p. 384.

Notation: $F$ is a number field and $\bar F$ is `AlgebraicClosure F`. $t_H \in T_b(F)$ is a rational point of the maximal torus of a `Choice` $b$ of the endoscopic group `A.H`. $f : T_{b,\bar F} \to T_{a,\bar F}$ is an isomorphism to the torus of a `Choice` $a$ of $G$, admissible via $x$ (`AdmissibleVia M A b a f x`). $y = i_a(f(t_H))$ is its image in $G(\bar F)$. The statement says that for every $\sigma \in \operatorname{Aut}(\bar F/F)$ the point $\sigma(y)$ is conjugate to $y$ in $G(\bar F)$ (`IsGaloisStableClass`). There is no regularity hypothesis.

The proof follows the argument given with the statement. Admissibility is Galois stable, so $\sigma(f)$ is admissible. Two admissible isomorphisms into the same torus differ by a geometric conjugation $g$. Since $t_H$ is rational, $\sigma(y) = i_a(\sigma(f)(t_H)) = g\,y\,g^{-1}$.

The [transport of points and Galois conjugation of tori](../AdmissibleImageGaloisStable.md) work independently of the triple. The lemmas in `GaloisTransfer.AdmissibleVia` apply those constructions to the dual embeddings of a `GaloisEllipticTriple`.

## Galois conjugates over the algebraic closure

Now $b$ is `algebraBaseMap F (AlgebraicClosure F)` and $a$ is `galoisBaseMap F (AlgebraicClosure F) σ`, i.e. $\operatorname{Spec}\sigma$.

- `GaloisConj.iso σ f` is `descentConj` for these maps. It is the Galois conjugate $\sigma(f)$ of an isomorphism $f : T_{\bar F} \cong U_{\bar F}$.
- `GaloisConj.galoisRepresentation_comp`: the Galois action on cocharacters (`cocharacterLattice.galoisRepresentation`) takes $\nu \circ f$ to $\sigma(\nu) \circ \sigma(f)$.
- `torusAction_apply_inv`: $\sigma$ undoes $\sigma^{-1}$ in the Galois action `torusAction` on the cocharacter lattice of a `Choice`.
- `dualPullback_galoisConj`: the dual pullback along $\sigma(f)$ of a point $z$ of the dual torus equals the dual pullback along $f$ of $z \circ \sigma$, precomposed with $\sigma^{-1}$.
- `AdmissibleVia.galoisConj`: if $f$ is admissible via $x$, then $\sigma(f)$ is admissible via $g_\sigma\, x\, h_\sigma^{-1}$. Here $g_\sigma$ and $h_\sigma$ realize the action of $\sigma$ on the dual tori of $T_a$ and $T_b$: $g_\sigma$ comes from the last clause of `IsDualEmbedding` for `M.isDual a`, and $h_\sigma$ is the lift of $\sigma$ in the extension `A.D.group` given by `GaloisEllipticTriple.exists_lift_embed`. The element $h_\sigma$ lies in the L-group of $G$ by `ExtensionDatum.le`. Membership of the conjugator in the dual group and the conjugation identity both follow by direct computation from these clauses and `dualPullback_galoisConj`.
- `baseChangeBasePointsEquiv_descentBasePoint`: under `baseChangeBasePointsEquiv`, transport along $\operatorname{Spec}\sigma$ becomes the action `G.affinePointMap (CommAlgCat.ofHom σ)` of $\sigma$ on $G(\bar F)$.

## The proof

- `AdmissibleVia.exists_descentBasePoint_eq_conj`: `AdmissibleVia.galoisConj` makes $\sigma(f)$ admissible. Then `exists_isConjugationComparison` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferUnique`) gives a point $g$ with `a.IsConjugationComparison K a g (f.symm ≪≫ GaloisConj.iso σ f)`. This is the hypothesis of `descentBasePoint_eq_conj` with $j = i_a$, which gives transport of $y$ equal to $g\,y\,g^{-1}$.
- `AdmissibleVia.isGaloisStableClass`: apply the group isomorphism `baseChangeBasePointsEquiv` and `baseChangeBasePointsEquiv_descentBasePoint`. This gives $\sigma(w) = c\,w\,c^{-1}$ for the image $w$ of $y$ in $G(\bar F)$ and the image $c$ of $g$, so $\sigma(w)$ and $w$ are conjugate.
- `admissibleImageGaloisStable` introduces the data of the statement and applies `AdmissibleVia.isGaloisStableClass`.
