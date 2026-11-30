# Commutativity of the unramified Hecke algebra of a hyperspecial subgroup (statement)

Module `Langlands.Representation.Hecke.HyperspecialCornerCommutativityStatement` contains one
proposition definition and no proof:

- `Langlands.Hecke.HyperspecialCornerCommutativityStatement` (universe parameter `u`).

Let `F` be a nonarchimedean local field, `G` a connected reductive group over `F` and `M` a
model of `G` over the valuation ring `𝒪[F]` whose special fibre is connected reductive. The image
`K = M(𝒪[F]) ≤ G(F)` of the integral points of `M` is a hyperspecial subgroup. The statement says
that the unramified Hecke algebra `C_c^∞(G(F) // K)`, the bi-`K`-invariant locally constant
compactly supported functions on `G(F)` under convolution, is commutative.

## Source

Getz–Hahn, *An Introduction to Automorphic Representations, with a view toward trace formulae*
(Graduate Texts in Mathematics 300, Springer, 2024), source `getz-hahn-2024-automorphic-representations`,
SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`:

- **Definition 2.4.1** (printed p. 58, PDF p. 75). A model of an affine `F`-scheme of finite type
  over a Dedekind domain `o` is an affine `o`-scheme of finite type `Spec A` with `A` an
  `o`-subalgebra of the generic coordinate algebra spanning it over `F`. The text after the
  definition explains that models are flat and that a flat affine `o`-scheme of finite type with
  an identification of its generic fibre is a model. For group schemes the model is again a group
  scheme whose group operations restrict to those of the generic fibre.
- **Theorem 2.4.3** and **Definition 2.4.4** (printed p. 59, PDF p. 76). A reductive `G` over a
  nonarchimedean local field is unramified if and only if it has a model over `𝒪_F` with
  reductive special fibre. A subgroup of `G(F)` of the form `𝒢(𝒪_F)` for such a model `𝒢` is
  called hyperspecial.
- **Definition 5.5.1** and **Theorem 5.5.2** (printed pp. 146–147, PDF pp. 161–162). For an
  unramified reductive `G` and a hyperspecial subgroup `K ≤ G(F)`, `C_c^∞(G(F) // K)` is the
  unramified (spherical) Hecke algebra, the subalgebra of the Hecke algebra of functions invariant
  on the left and on the right under `K`. Theorem 5.5.2 says that it is commutative. The book
  points to the Satake isomorphism (its Theorem 7.2.1) for a proof.

Throughout the book reductive groups are connected (Definition 1.5.7 and the remark after it,
printed p. 15, PDF p. 32), so "reductive special fibre" there is the connected reductivity of the
special fibre required here.

Tits, *Reductive groups over local fields*, in *Automorphic Forms, Representations and
L-Functions*, Proc. Sympos. Pure Math. 33, part 1 (1979), pp. 29–69, source
`tits-1979-reductive-groups-local-fields` (retained Corvallis Part I volume, SHA-256
`3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`), 3.8.1 (printed p. 55,
PDF p. 59), gives the same description: the hyperspecial subgroups of `G(F)` are the groups of
integral points of the smooth group schemes over `𝒪_F` with generic fibre `G` and reductive
reduction, whose special fibres are then connected.

The October 2026 authors' errata, source `getz-hahn-2024-errata-2026-10`, SHA-256
`e641ec2a5485443f792935afe5ae4940323755968f784ce290a96d9cd76fc1c2`, were read in full
(PDF pp. 1–5). They list nothing for Chapter 2 and, for Chapter 5, only a correction in §5.3; no
entry concerns the passages above.

## Setting and notation from the Library

- `IsNonarchimedeanLocalField F` is Mathlib's class, for a field with a `ValuativeRel` and a
  topology. `𝒪[F]` is the valuation ring `Valuation.integer (ValuativeRel.valuation F)` and
  `𝓀[F]` its residue field, both with the canonical algebra maps.
- `G : GroupScheme (Spec (CommRingCat.of F))` with `IsConnectedReductive G` (module
  `Langlands.GroupScheme.Reductive.Basic`): smooth, affine, connected, with trivial geometric
  unipotent radical. The proposition derives from this proof the instances `IsAffineHom G.X.hom`,
  `IsAffine G.X.left` and `Smooth G.X.hom` that the topology and group structure below require;
  they are not additional hypotheses.
- `M : IntegralModel ↥𝒪[F] F G` (module `Langlands.GroupScheme.IntegralModel`) is an affine, flat,
  locally finite type group scheme `M.group` over `Spec 𝒪[F]` with a specified isomorphism
  `M.genericIso` of group schemes from its generic fibre to `G`. This is the Library's form of
  Definition 2.4.1 with its group-scheme convention. The special fibre is the actual base change
  `(GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group`.
- `M.integralPoints : Subgroup (rationalPoints G)` is the image of the group of `𝒪[F]`-sections
  of `M.group` in the group `rationalPoints G` of `F`-points of `G`, by restriction along
  `𝒪[F] → F` followed by `M.genericIso`. This is the subgroup `𝒢(𝒪_F)` of Definition 2.4.4.
- `G(F) = rationalPoints G` carries `rationalPointTopology F G.X`, the topology of evaluation of
  regular functions, which makes it a topological group
  (`rationalPoint_isTopologicalGroup`, module
  `Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups`), and its Borel σ-algebra.
- For a left Haar measure `ν` on `G(F)` and a compact open subgroup `K`,
  `Hecke.HeckeAlgebra.Corner ν K hK` (module `Langlands.Representation.Hecke.Corner`) is the ring of
  bi-`K`-invariant Schwartz–Bruhat functions (locally constant, compactly supported, complex
  valued) on `G(F)`, with the product `(f * g)(x) = ∫ f(y) g(y⁻¹ x) dν(y)` of the Hecke algebra
  `HeckeAlgebra ν`. This is the algebra `C_c^∞(G(F) // K)` of Definition 5.5.1. Its Lean
  multiplication is the convolution, and `f * g = g * f` is commutativity of convolution.

## Statement

**Data.** A universe `u`; a field `F : Type u` with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`; a group scheme `G` over `Spec F` and a proof
`hG : IsConnectedReductive G`; a model `M : IntegralModel ↥𝒪[F] F G`.

**Hypothesis.** The special fibre of `M` is connected reductive:
`IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group)`.

**Conclusion.** With the rational-point topology and the Borel σ-algebra on `G(F)`: for every
open subgroup `K : OpenSubgroup (rationalPoints G)`, every proof `hK` that the set `K` is compact,
with `K.toSubgroup = M.integralPoints`, and every measure `ν` on `G(F)` with `ν.IsHaarMeasure`,
every `f g : HeckeAlgebra.Corner ν K hK` satisfy `f * g = g * f`.

## Remarks on the formalization

- **Quantifiers.** The proposition ranges over every nonarchimedean local field (equal and mixed
  characteristic alike), every connected reductive `G`, every model with connected reductive
  special fibre, every such `K` and every Haar measure. It assumes no splitness, unramifiedness,
  restriction on the residue characteristic, smoothness of `M` or normalization of the measure.
  Unramifiedness of `G` is not a hypothesis because Theorem 2.4.3 derives it from the existence of
  the model; smoothness of the model is observed after Definition 2.4.4 and belongs to a proof.
  The binders and the special-fibre hypothesis are those of the Library's
  `Langlands.GroupScheme.IntegralModel.MaximalCompactStatement` and
  `Langlands.GroupScheme.IntegralModel.BuildingComparisonStatement`.
- **The subgroup `K`.** The corner algebra is defined for an open subgroup with compact
  underlying set, so `K` is bound as an `OpenSubgroup` together with a compactness proof and the
  equation `K.toSubgroup = M.integralPoints`. The proposition therefore asserts neither openness
  nor compactness of `M.integralPoints`. Both are proved in the Library
  (`Langlands.GroupScheme.IntegralModel.isOpen_integralPoints_localField` and
  `Langlands.GroupScheme.IntegralModel.isCompact_integralPoints_localField`), so a suitable `K`
  exists for every model and the conclusion is not vacuous.
- **The measure.** The corner algebra is defined for a given left Haar measure, so the measure is
  bound. Replacing `ν` by `t • ν` with `t > 0` multiplies every product by `t`, so commutativity
  does not depend on the choice of the Haar measure. The book does not fix a measure in
  Theorem 5.5.2.
- **Unit.** The Library makes `HeckeAlgebra.Corner ν K hK` a ring (`HeckeAlgebra.Corner.ring`)
  whose unit is `normalizedIndicator ν K hK = ν(K)⁻¹ · 1_K`; its multiplication is the same
  convolution as that of the underlying `NonUnitalRing`. The statement concerns only the
  multiplication.

## Use and provenance

The statement is Getz–Hahn Theorem 5.5.2, with the hyperspecial subgroup written as the
integral-point image of a model with connected reductive special fibre (Definition 2.4.4) and the
Hecke algebra as the Library's `HeckeAlgebra.Corner`. It is the local input for
`Langlands.Hecke.IntegralFamilyCornerCommutativityStatement` (module
`Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityStatement`): the Markdown of that
module explains why the subgroups of an integral family agree, at almost all places, with the
integral-point images of models with connected reductive special fibre. At those places its
conclusion follows from the present statement once the local points of `G` at the place are
compared with the rational points of the base change of `G` to the completion.

The Library proves the commutativity of the spherical Hecke algebra of `GL_(r+1)` over a
`PadicField` (`Langlands.Unramified.sphericalHeckeAlgebra_mul_comm`, module
`Langlands.Representation.Unramified.SphericalHeckeCommutativity`) by Gelfand's argument
(`Langlands.Hecke.HeckeAlgebra.Corner.mul_comm_of_measurePreserving`, module
`Langlands.Representation.Hecke.GelfandTrick`). This file states the general theorem and does not
prove it.
