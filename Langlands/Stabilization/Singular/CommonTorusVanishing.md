# Ramified spherical vanishing at an arbitrary common maximal torus

`CommonTorusVanishingStatement` formulates the cancellation in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§7.4–7.5, pp. 387–389, using a common rational maximal torus as in §§3.1 and 5.6. The torus may be nonelliptic.

Let $F$ be a nonarchimedean local field of characteristic zero with its valuation and topology. Let $G$ be connected reductive with simply connected derived group. Fix a reductive model $N$ over the valuation ring, and let $K$ be its subgroup of integral points. One can choose Galois pinning data over the algebraic closure with rational chamber and integral realization `LiePinnedModel` for $N$, uniformly in the following data.

For any semisimple $x\in G(F)$ the full centralizer $I$ is connected reductive. If $i:T\to G$ is a maximal torus over $F$ with $x=i(t)$ for $t\in T(F)$, then $i$ lifts uniquely to $a:T\to I$ and $a$ is a maximal torus. Given a Galois-invariant complex character $\kappa$ of the algebraic fundamental group of $I$, let $s$ be its restriction via $a$ to the geometric cocharacter lattice of $T$.

Suppose $H$ is quasi-split over $F$ and does not split over the maximal unramified extension. Assume there exists a maximal torus embedding $j:T\to H$ over $F$ such that the geometric root and coroot pairs of $(H,j)$ are exactly the pairs of $(G,i)$ satisfying $s(\alpha^\vee)=1$.

Then `HasModelCancellation` holds. The rational classes in the geometric class of $x$ are finite, representatives exist and the singular weight $W$ is uniquely determined. There is a rational automorphism preserving $K$ and given geometrically by a point of the pinned torus acting by conjugation. For every bi-$K$-invariant complex function and every choice of representatives $y_c$ the signed sum
$$
 \sum_c W(c)\, e(G_{y_c})\, O_{y_c}(f)
$$
vanishes under the measure hypotheses of `VanishesWithTransport`. These use a common regular bi-invariant Haar measure on $G(F)$, regular bi-invariant Haar measures on the centralizers and compatible measures on the left quotients, all on Borel spaces. Centralizer measures must correspond under the automorphism followed by rational conjugation. The integrals have the convention of `ConjugacyMeasures.integral`. The result assumes the stated condition on geometric pairs and leaves the construction of such embeddings from an endoscopic triple separate.
