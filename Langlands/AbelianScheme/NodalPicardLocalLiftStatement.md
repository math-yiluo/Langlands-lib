# Line bundles on the normalization of a nodal curve lift locally on the base

`Langlands.AbelianScheme.NodalPicardLocalLiftStatement` says that, for a
curve `X` over a field `k` presented by a `NodalNormalization`, any family of
line bundles on the base changes `C i ×_k T` of the components of the
normalization comes, Zariski locally on `T`, from one line bundle on
`X ×_k T`.
The module states the proposition and does not prove it.

## Statement

The universe is `u`. Let

- `k` be a field, `X` a scheme and `p : X ⟶ Spec k` a morphism;
- `D : NodalNormalization p` (`Langlands/AbelianScheme/NodalNormalization.lean`),
  with components `C i` (`i : Fin D.numComponents`) and structure morphisms
  `D.c i : C i ⟶ Spec k`;
- `T` a scheme over `k` (an object of `Over (Spec k)`), line bundles
  `L i ∈ Pic (C i ×_k T)` for all components `i` (`Scheme.Pic` is the
  Picard group of isomorphism classes of line bundles), and a point `t` of
  `T`.

Then there are an open subscheme `U` of `T` containing `t` and a line bundle
`M` on `X ×_k U`, the fibre product of `p` and `U.ι ≫ T.hom`, such that for
every component `i`

`Scheme.Pic.map (D.baseChange i U) M = Scheme.Pic.map (baseChangeMap (D.c i) ι) (L i)`

in `Pic (C i ×_k U)`. Here `U` is regarded as the scheme
`Over.mk (U.ι ≫ T.hom)` over `k`, `ι = Over.homMk U.ι rfl` is its inclusion
into `T` as a morphism over `k`, `D.baseChange i U : C i ×_k U ⟶ X ×_k U` is
the base change of the normalization morphism `ν i`, and
`baseChangeMap (D.c i) ι : C i ×_k U ⟶ C i ×_k T` is the base change of the
inclusion. So the pullback of `M` to each `C i ×_k U` is the restriction of
`L i`.

## Mathematical background

The scheme `X ×_k U` is the pinching of `∐ᵢ C i ×_k U` that identifies,
over each node, the two sections `U ⟶ C i ×_k U` given by its branch points:
the equalizer description of `𝒪_X` in `NodalNormalization` is preserved by
the flat base change from `k` to `U`.
By the patching of projective modules over fibre products, a line bundle on
`X ×_k U` is given by line bundles on the `C i ×_k U` together with, for each
node, an isomorphism between their restrictions along the two sections. These
restrictions are finitely many line bundles on `U`; on a neighbourhood `U`
of `t` on which all of them are trivial, such isomorphisms exist, and the
restrictions of the `L i` glue to `M`.

## Relation to the sources

- Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
  `bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF
  page `p + 7`), §9.2, Example 8 and its proof (printed pp. 246–247): the
  map `π* : Pic⁰_{X/k} ⟶ ∏ᵢ Pic⁰_{X̃ᵢ/k}` is an epimorphism, which the proof
  derives from the vanishing of `R¹f_*` of the sheaf `π_* 𝒪_X̃^* / 𝒪_X^*`
  concentrated at the double points. The proposition is the corresponding
  local surjectivity on the level of line bundles on `X ×_k T`, Zariski
  locally on `T`.
- Daniel Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math.
  France 131 (2003), registered as `ferrand-conducteur-descente-pincement-2003`,
  Théorème 2.2 (pp. 559–560): for a fibre product of rings `A = B ×_{B'} A'`
  with `A' ⟶ B'` surjective, finitely generated projective `A`-modules
  correspond to triples of a finitely generated projective `B`-module, a
  finitely generated projective `A'`-module and an isomorphism of their
  extensions to `B'` (Milnor's patching, Remarque 2.3 b)).
- The Stacks Project, Chapter *Algebraic Curves* (tag 0BRV), registered as
  `stacks-project-ed88ff78-algebraic-curves`, Lemma 15.5 (tag 0C1M): for the
  glueing `f : X' ⟶ X` of two points over an algebraically closed field
  `k`, the pullback `Pic(X) ⟶ Pic(X')` is surjective, the case `T = Spec k`
  with one node.

The formulation for arbitrary `k`-schemes `T`, Zariski locally on `T`, is
internal to the Library.
