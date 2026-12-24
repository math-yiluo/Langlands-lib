# Reduction of the rational transfer to its five steps

This module proves `GaloisTransfer.RationalTransferExistenceReductionStatement` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferSteps`). That statement says that five step statements together imply `RationalTransferExistenceStatement` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransfer`), the existence half of the assignment in Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b), printed p. 384. The page of `Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferSteps` explains the five steps and their mathematical sources. This module proves none of the steps: it only chains them.

The module imports `Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferSteps` and `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferUnique`. Notation is as on the page of `RationalTransferSteps`: $F$ is a number field, $\bar F$ is `AlgebraicClosure F`, a subscript $\bar F$ denotes base change along `algebraBaseMap F (AlgebraicClosure F)`, and for a `Choice` $a$, $T_a$ is its torus and $i_a$ its inclusion.

## `admissibleVia_trans`

Let `M : DualModel F G L` and `A : GaloisEllipticTriple F L`. Let $f : T_{b,\bar F} \to T_{a,\bar F}$ satisfy `AdmissibleVia M A b a f x`, and let $e : T_{a,\bar F} \to T_{a',\bar F}$ be an isomorphism. Suppose $x'$ lies in `L.dual` and $x' \, \hat\imath_{a'}(z) \, x'^{-1} = \hat\imath_a(\hat e(z))$ for every point $z$ of the dual torus of $a'$, where $\hat\imath$ is `M.embed` and $\hat e$ is `dualPullback a a' e.hom`. Then the composite `f ≪≫ e` satisfies `AdmissibleVia M A b a' (f ≪≫ e) (x'⁻¹ * x)`.

Proof in Lean. The element $x'^{-1} x$ lies in `L.dual` because `L.dual` is a subgroup. For the conjugation identity, `dualPullback_comp` rewrites the dual of the composite as the composite of the duals. The admissibility of $f$, applied to $\hat e(z)$, gives $x \, \hat\imath_b(\hat f(\hat e(z))) \, x^{-1} = \hat\imath_a(\hat e(z))$, and the hypothesis on $x'$ rewrites the right side as $x' \hat\imath_{a'}(z) x'^{-1}$. A `calc` chain with `group` then gives
$$(x'^{-1} x)\, \hat\imath_b(\hat f(\hat e(z)))\, (x'^{-1} x)^{-1} = x'^{-1} (x' \hat\imath_{a'}(z) x'^{-1}) x' = \hat\imath_{a'}(z).$$

## `rationalTransferExistenceReduction`

The theorem `rationalTransferExistenceReduction : RationalTransferExistenceReductionStatement` takes the five step hypotheses `hA`, `hB1`, `hB2`, `hD`, `hE` and then the data of `RationalTransferExistenceStatement`: a dual model `M`, quasi-splitness `hqs`, simple connectedness of derived groups `hsc`, an elliptic triple `A`, a strong representative `r` of `A.H` and the hypothesis `HasStrongImage M A r`. The proof runs as follows.

1. `HasStrongImage` gives a `Choice` $a$ of $G$, an isomorphism $f : T_{r.a,\bar F} \to T_{a,\bar F}$, an element $x$ with `AdmissibleVia M A r.a a f x`, and the fact that $i_{a,\bar F}$ represents the centralizer in $G_{\bar F}$ of the point $y = i_a(f(t_H))$, where $t_H$ is the point `r.t` viewed in $T_{r.a}(\bar F)$ via `baseChangeSectionHom`.
2. `hA` makes the class of $y$ Galois stable.
3. `hB1`, applied with `hqs`, `hsc`, the centralizer fact and Galois stability, gives $\gamma_0 \in G(F)$ and $g \in G(\bar F)$ with $g y g^{-1} = \gamma_0$.
4. `hB2`, applied with `hqs.isConnectedReductive`, gives a `Choice` $a'$, a point $t' \in T_{a'}(F)$ with $i_{a'}(t') = \gamma_0$, the fact that $i_{a'}$ represents the centralizer of $\gamma_0$ in $G$, and an isomorphism $e : T_{a,\bar F} \to T_{a',\bar F}$ that is the restriction of conjugation by $g$ (`Choice.IsConjugationComparison`) and takes $f(t_H)$ to $t'$.
5. The forward direction of `M.compare a a' e`, applied to $g$ and that comparison, gives $x' \in$ `L.dual` realizing the dual of $e$ by conjugation. `admissibleVia_trans` makes `f ≪≫ e` admissible with element $x'^{-1} x$.
6. The point of $T_{a',\bar F}$ obtained from $t_H$ by `f ≪≫ e` is $t'$: after rewriting with the equation $e(f(t_H)) = t'$ of step 4, both sides agree by `rfl`.
7. After rewriting the centralizer fact of step 4 with $i_{a'}(t') = \gamma_0$, `hD` gives an isomorphism $f_0 : T_{r.a} \to T_{a'}$ over $F$ whose base change is `f ≪≫ e` and with $f_0(t_H) = t'$. Rewriting with the first equation, the base change of $f_0$ is admissible with element $x'^{-1} x$.
8. `hE`, applied to $f_0$, its admissible base change and the ellipticity `r.elliptic` of the torus of `r`, makes $T_{a'}$ elliptic in $G$.

The result is the strong representative with `Choice` $a'$, point $t'$, the ellipticity of step 8 and the centralizer fact of step 7, together with $f_0$, the element $x'^{-1} x$, the equation $f_0(t_H) = t'$ and the admissibility of the base change of $f_0$.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
