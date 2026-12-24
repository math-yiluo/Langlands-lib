# Steps of the rational transfer of strongly regular elliptic classes

The five propositions in `RationalTransferExistenceReductionStatement` split `RationalTransferExistenceStatement` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransfer`) into steps. That statement is the existence half of the assignment in Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b), printed p. 384. It uses the vocabulary of `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer`: `Choice` (a rational maximal torus with a simply connected cover of the derived group), `AdmissibleVia`, `StrongRepresentative` and `HasStrongImage`. Throughout, $F$ is a number field and $\bar F$ is `AlgebraicClosure F`. For a `Choice` $a$, $T_a$ is its torus and $i_a : T_a \to G$ its inclusion. A subscript $\bar F$ denotes base change along `algebraBaseMap F (AlgebraicClosure F)`.

The [Galois stability predicate and steps 2 and 3](../RationalTransferSteps.md) are independent of the endoscopic triple. Steps 1, 4 and 5 in `GaloisTransfer` use `GaloisEllipticTriple` and the admissibility relation of [regular transfer](RegularTransfer.md).

## Galois-stable classes

`IsGaloisStableClass w` is a predicate on a point $w$ of `G.affinePoints (CommAlgCat.of F (AlgebraicClosure F))`, i.e. on a point $w \in G(\bar F)$; it is the type behind `GeometricClass`. It says that for every $\sigma \in \operatorname{Aut}(\bar F/F)$, the point $\sigma(w)$ is conjugate to $w$ in $G(\bar F)$. Here $\sigma(w)$ is `G.affinePointMap (CommAlgCat.ofHom σ) w`. Equivalently, the geometric conjugacy class of $w$ is defined over $F$.

The statements below give points of the base change $G_{\bar F}$ as elements of `rationalPoints` of that base change. They pass to $G(\bar F)$ through `baseChangeBasePointsEquiv`.

## The five steps

Let $t_H \in T_b(F)$ be a rational point of a maximal torus of the endoscopic group $H$, given by a `Choice` $b$ of `A.H`. Let $f : T_{b,\bar F} \to T_{a,\bar F}$ be an isomorphism to a rational maximal torus of $G$ that is admissible (`AdmissibleVia M A b a f x`). Put $\tau = f(t_H) \in T_a(\bar F)$ and $y = i_a(\tau) \in G(\bar F)$.

1. **`AdmissibleImageGaloisStableStatement`.** The class of $y$ is Galois stable. The statement has no regularity hypothesis.

   The reason is that admissibility is Galois stable. The last clause of `IsDualEmbedding` realizes the Galois action on the dual tori of $G$ by conjugation by elements of the L-group of $G$. For $H$, `GaloisEllipticTriple.exists_lift_embed` gives, for each $\sigma$ separately, a lift of $\sigma$ in the extension $\mathcal H$ of the triple that realizes the action of $\sigma$ on the dual torus of $H$; no section of $\mathcal H$ over the Galois group is needed. The extension lies in the L-group of $G$ (`ExtensionDatum.le`). So $\sigma(f)$ is again admissible for every $\sigma$. Two admissible isomorphisms differ by a geometric conjugation (`DualModel.compare`), and $\sigma(y) = i_a(\sigma(f)(t_H))$ because $t_H$ is rational.

2. **`StronglyRegularStableClassRationalStatement`.** Let $G$ be quasi-split, with simply connected derived group for every `Choice`. Let $y \in G(\bar F)$ have centralizer in $G_{\bar F}$ represented by the base change of the inclusion of a rational maximal torus. If the class of $y$ is Galois stable, some $\gamma_0 \in G(F)$ satisfies $g y g^{-1} = \gamma_0$ for some $g \in G(\bar F)$.

   This is the strongly regular case of Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), Theorem 4.1, printed p. 791. That theorem says that a quasi-split group with simply connected derived group is "c-complete": every semisimple element whose conjugacy class is defined over $F$ is conjugate to an element of $G(F)$. The statement `Langlands.GroupScheme.QuasiSplitRegularClassRationalStatement` is the simply connected semisimple case over a finite Galois extension. It is not this statement.

3. **`RationalCentralizerTorusStatement`.** Let $G$ be connected reductive (`IsConnectedReductive`) and let $\tau \in T_a(\bar F)$ be such that the centralizer of $i_a(\tau)$ in $G_{\bar F}$ is represented by $i_{a,\bar F}$. Let $g\, i_a(\tau)\, g^{-1} = \gamma_0$ with $\gamma_0 \in G(F)$ and $g \in G(\bar F)$. Then there is a `Choice` $a'$ and a point $t' \in T_{a'}(F)$ with $i_{a'}(t') = \gamma_0$, and $i_{a'}$ represents the centralizer of $\gamma_0$ in $G$. There is also an isomorphism $e : T_{a,\bar F} \to T_{a',\bar F}$ with $e(\tau) = t'$ such that $\operatorname{Ad}(g)$ restricts to $e$ (`Choice.IsConjugationComparison`).

   This is the standard fact that a rational strongly regular element has a maximal $F$-torus as centralizer. The centralizer of $\gamma_0$ is a closed subgroup over $F$. Its base change is the centralizer of $\gamma_0$ in $G_{\bar F}$, the conjugate $g T_{a,\bar F} g^{-1}$, so it is a maximal torus. The torus property and maximality descend from $\bar F$ to $F$.

4. **`AdmissibleDescentStatement`.** Let $t' \in T_a(F)$ have centralizer in $G$ represented by $i_a$. Let $f : T_{b,\bar F} \to T_{a,\bar F}$ be admissible with $f(t_H) = t'$. Then $f$ is the base change of an isomorphism $f_0 : T_b \to T_a$ over $F$, and $f_0(t_H) = t'$.

   For each $\sigma$, $\sigma(f)$ is admissible, as in step 1, and also takes $t_H$ to $t'$. By `DualModel.compare`, $f^{-1} \circ \sigma(f)$ is the restriction of $\operatorname{Ad}(g_\sigma)$ for some $g_\sigma \in G(\bar F)$. This restriction fixes $t'$, so $g_\sigma$ centralizes $t'$ and lies in $T_a(\bar F)$. Since $T_a$ is commutative, $\sigma(f) = f$, and Galois descent gives $f_0$. This is the passage in §6.10(b) of Kottwitz (1986) where $T_H$ and the centralizer of $\gamma_0$ are identified over $F$.

5. **`AdmissibleEllipticStatement`.** Let $G$ be quasi-split with simply connected derived groups. Let $f : T_b \to T_a$ be an isomorphism over $F$ whose base change is admissible. If $T_b$ is elliptic in $H$ (`IsEllipticTorus`), then $T_a$ is elliptic in $G$.

   On the dual side, a rational admissible isomorphism identifies the Galois-fixed points of the two dual tori. Ellipticity of $T_b$ places the identity component of the fixed points of $\hat T_b$ in the centre of $\hat H$. Ellipticity of the datum (`GaloisEllipticDatum.elliptic`) places the identity component of the Galois-fixed centre of $\hat H$ in the centre of $\hat G$. This is the ellipticity of the centralizer of $\gamma_0$ used in §6.10(b) of Kottwitz (1986).

## The reduction

`RationalTransferExistenceReductionStatement` asserts that the five statements together imply `RationalTransferExistenceStatement`. Mathematically the order is as follows. `HasStrongImage` gives $a$, $f$ and $x$, and the centralizer of $y = i_a(f(t_H))$ is represented by $i_{a,\bar F}$. Step 1 makes the class of $y$ Galois stable. Step 2 gives $\gamma_0$ and $g$. Step 3 gives $a'$, $t'$ and $e$. By `DualModel.compare`, the dual of $e$ is realized by conjugation by some $x'$, so $f$ followed by $e$ is admissible with $x'^{-1} x$, and it takes $t_H$ to $t'$. Step 4 descends it to $f_0$ over $F$. Step 5 makes $T_{a'}$ elliptic, so $a'$ and $t'$ form a `StrongRepresentative`.
