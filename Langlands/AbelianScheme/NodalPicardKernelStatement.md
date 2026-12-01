# The torus part of the Picard functor of a nodal curve

`Langlands.AbelianScheme.NodalPicardKernelStatement` says that, for a proper
connected curve `X` over a field `k` presented by a `NodalNormalization`, the
line bundles on `X ×_k T` whose pullbacks to the base changes `C i ×_k T` of
the components of the normalization come from `T` are, modulo line bundles
from `T`, exactly the members of one
family parametrized by the split torus `𝔾_m^r` over `k`, for some `r`. The
module states the proposition and does not prove it.

## Statement

The universe is `u`. Let

- `k` be a field, `X` a scheme and `p : X ⟶ Spec k` a proper morphism with
  `X` connected (`ConnectedSpace X`);
- `D : NodalNormalization p` (`Langlands/AbelianScheme/NodalNormalization.lean`),
  with components `C i` (`i : Fin D.numComponents`), structure morphisms
  `D.c i : C i ⟶ Spec k`, and, for a scheme `T` over `k` (an object of
  `Over (Spec k)`), the base changes
  `D.baseChange i T : C i ×_k T ⟶ X ×_k T` of the normalization morphisms.

Write `G = splitTorus (Spec k) (ULift (Fin r))`
(`Langlands/GroupScheme/Torus/Split.lean`), the split torus `𝔾_m^r` over
`k`, whose points `x : T ⟶ G.X` over a `k`-scheme `T` are the `r`-tuples of
global units of `T` and form a group under pointwise multiplication. For a
line bundle `𝓛` on `X ×_k G` and such a point `x`, write
`𝓛(x) = Scheme.Pic.map (baseChangeMap p x) 𝓛`, the pullback of `𝓛` along
`X ×_k T ⟶ X ×_k G`. Here `Scheme.Pic` is the Picard group of isomorphism
classes of line bundles, `Scheme.Pic.map` its pullback, and
`baseChangeMap p x = pullback.map p T.hom p G.hom (𝟙 X) x.left (𝟙 _)`.

The proposition asserts that there are `r : ℕ` and a line bundle `𝓛` on
`X ×_k G` such that, for every scheme `T` over `k`:

1. `𝓛(x * y) = 𝓛(x) * 𝓛(y)` in `Pic (X ×_k T)` for all points `x`, `y`
   of `G` over `T`;
2. `Scheme.Pic.map (D.baseChange i T) (𝓛(x)) = 1` for every point `x` and
   every component `i`: the pullback of `𝓛(x)` to `C i ×_k T` is trivial;
3. every line bundle `L` on `X ×_k T` whose pullback to each `C i ×_k T`
   lies in the image of `Pic T` under the pullback along the projection
   `pullback.snd (D.c i) T.hom : C i ×_k T ⟶ T` has the form
   `L = 𝓛(x) * Scheme.Pic.map (pullback.snd p T.hom) M` for a point `x` of
   `G` over `T` and a line bundle `M` on `T`;
4. if `𝓛(x)` lies in the image of `Pic T` under the pullback along
   `pullback.snd p T.hom : X ×_k T ⟶ T`, then `x = 1`.

Together, `x ↦ 𝓛(x)` induces an isomorphism from the group `G(T)` onto the
kernel of
`Pic (X ×_k T) / Pic T ⟶ ∏ᵢ Pic (C i ×_k T) / Pic T`, naturally in `T`.

## Mathematical background

The scheme `X ×_k T` is the pinching of `∐ᵢ C i ×_k T` that identifies, over
each node `e`, the two sections `T ⟶ C i ×_k T` given by the branch points of
`e`: the equalizer description of `𝒪_X` in `NodalNormalization` is preserved
by the flat base change from `k` to `T`. By the patching of projective modules over fibre products, a line bundle
on `X ×_k T` is the same as a line bundle `L'` on `∐ᵢ C i ×_k T` together
with, for each node, an isomorphism between the restrictions of `L'` to the
two sections. When `L'` is trivial on every component, and since
`H⁰(C i ×_k T, 𝒪) = H⁰(T, 𝒪)` for the proper geometrically connected curves
`C i`, these data reduce to one unit of `T` per node, modulo the units of
`T` attached to the components. For a connected `X` the dual graph is
connected, the components and the nodes of a spanning tree absorb all but
`r = numNodes - numComponents + 1` of the node units, and the line bundle
`𝓛` is obtained by glueing the trivial bundle on `∐ᵢ C i ×_k G` with the
`r` coordinates of `G` at the remaining nodes. The proposition does not fix
the value of `r`.

## Relation to the sources

- Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
  `bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF
  page `p + 7`), §9.2, Example 8 and its proof (printed pp. 246–247): the
  kernel of `π* : Pic⁰_{X/k} ⟶ ∏ᵢ Pic⁰_{X̃ᵢ/k}` is a torus, computed from
  the exact sequence `1 → 𝒪_X^* → π_* 𝒪_X̃^* → π_* 𝒪_X̃^* / 𝒪_X^* → 1`,
  whose last term is concentrated at the double points with fibre `k^*`
  there, and its rank is the rank of `H¹` of the dual graph. The proposition
  is a form of this computation on `T`-valued points, with line bundles on
  `X ×_k T` modulo line bundles on `T` in place of the Picard functor.
- Daniel Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math.
  France 131 (2003), registered as `ferrand-conducteur-descente-pincement-2003`,
  Théorème 2.2 (pp. 559–560): for a fibre product of rings `A = B ×_{B'} A'`
  with `A' ⟶ B'` surjective, finitely generated projective `A`-modules
  correspond to triples of a finitely generated projective `B`-module, a
  finitely generated projective `A'`-module and an isomorphism of their
  extensions to `B'` (Milnor's patching, Remarque 2.3 b)). In the example
  of §6.2 (p. 574), the line bundles on a pinching are obtained by glueing
  the structure sheaves along the identity and along the multiplication by a
  unit `α ∈ k^×`, which gives `k^× ≅ Pic(X)` there.
- The Stacks Project, Chapter *Algebraic Curves* (tag 0BRV), registered as
  `stacks-project-ed88ff78-algebraic-curves`, Lemma 15.5 (tag 0C1M): for the
  glueing `f : X' ⟶ X` of two points `a`, `b` over an algebraically closed
  field there is an exact sequence `k^* → Pic(X) → Pic(X') → 0`, with first
  map injective when `X'` is proper and `a`, `b` lie on the same connected
  component of `X'`, and zero when they lie on different ones.

The formulation with a single universal line bundle on `X ×_k 𝔾_m^r`, for
arbitrary `k`-schemes `T` and without fppf sheafification, is internal to
the Library.
