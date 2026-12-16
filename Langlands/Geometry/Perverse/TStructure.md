# Recovering the middle t-structure from the degree-zero cut

Work over a scheme $X$ whose topological space is noetherian, with a prime $\ell$ and the bounded constructible category `Db ℓ X` of [the middle bounds](Basic.md). This hypothesis on the space supplies the triangulated structure on the full subcategory. The argument concerns a fixed scheme and uses no choice of a base field.

`HasMiddleCut ℓ X n` means that for each $K$ there is an ambient distinguished triangle
$$
 A\longrightarrow K\longrightarrow B\longrightarrow A[1]
$$
with $A$ and $B$ in `Db ℓ X`, satisfying `le ℓ X n` and `ge ℓ X (n + 1)` respectively. This is the conclusion of `MiddleTruncationStatement` at one scheme and one cut after quantifying over $K$.

`MiddleStructureStatement` asks for the following implication. Given `HasMiddleCut ℓ X 0`, there exists a Mathlib `Triangulated.TStructure` on `Db ℓ X` whose two families of predicates are exactly `le ℓ X` and `ge ℓ X`. Every integer cut then exists in the same ambient sense. Moreover, for every integer $n$ there is a functor to the full subcategory `Heart ℓ X` which, followed by its inclusion, is naturally isomorphic to
$$
 K\longmapsto {}^p\tau_{\ge 0}{}^p\tau_{\le 0}(K[n]).
$$
Here `truncGELE 0 0` applies the upper truncation first. The shift puts ordinary degree $n$ of the input in degree zero before truncation.

The implication isolates the formal part of the construction from the geometric existence of a cut. It is derived from the t-structure axioms and truncations in Beilinson, Bernstein and Deligne, *Faisceaux pervers* (1982), §1.3, especially 1.3.1 and 1.3.4 (pp. 29–30), with the point bounds in §2.2 and the middle convention of (4.0.1). The translation uses the induced triangulation of a full subcategory and Mathlib's `TStructure.truncGELE`. The statement does not assert the hypothesis or a decomposition theorem.
