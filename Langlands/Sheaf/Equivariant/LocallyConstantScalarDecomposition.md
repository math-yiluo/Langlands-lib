# Scalar decomposition of descended locally constant sheaves

The module `Langlands.Sheaf.Equivariant.LocallyConstantScalarDecomposition` compares two
descended sheaves of locally constant functions on a base `Y`. One has coefficients in a
`K`-module `W`. The other has coefficients in a `Λ`-module `M`, for a field extension `K → Λ`,
with `M` playing the role of `Λ ⊗[K] W`. When `M` has coordinates `c : M ≃ₗ[K] (B →₀ W)` over a
basis `b` of `Λ` over `K`, the module identifies the restriction of scalars of the `Λ`-sheaf with
the sheaf of locally finite `B`-indexed families of sections of the `K`-sheaf. This is the input
`e`, `he` of `Langlands.Cohomology.CompactScalarExtension.nonempty_baseChange_linearEquiv`. All
declarations are in the namespace `Langlands.Sheaf.Equivariant.LocallyConstantScalarDecomposition`.

## Setting

- `locallyConstant X R M` is the `LocalSectionDescent.LocalSubmodules` of locally constant
  `M`-valued functions on the open subsets of a space `X` (`mem_locallyConstant`). Membership is
  local because local constancy is.
- `p : X ⟶ Y` is a continuous map, `r : Lb → X → X → Prop` a family of labelled relations, and
  `hr` says that labelled pairs lie in one fibre of `p`. The transformations are
  `aK k x y : W →ₗ[K] W` and `aΛ k x y : M →ₗ[Λ] M`, and `M` is also a `K`-module with
  `IsScalarTower K Λ M`.
- `sheafK p r hr aK` and `sheafΛ p r hr aΛ` are the sheaves `LocalSectionDescent.sheaf` of these
  locally constant functions, on `Y`, of `K`-modules and of `Λ`-modules. Their sections over `V`
  (`SecK`, `SecΛ`) are the locally constant functions `f` on `p⁻¹ V` with `f y = a k x y (f x)`
  whenever `r k x y`.

## The map induced by `j`

Let `j : W →ₗ[K] M` satisfy `aΛ k x y (j w) = j (aK k x y w)` (hypothesis `ha`).
`toSections` composes sections with `j`, as a map of `K`-modules into the restriction of
scalars, and `toSheafΛ p r hr aK aΛ j ha : sheafK ⟶ res (sheafΛ)` is the resulting map of
sheaves of `K`-modules (`toSheafΛ_app_apply`). Here `res` is
`CompactScalarExtension.res Y K Λ`.

## The decomposition

Let `c : M ≃ₗ[K] (B →₀ W)` satisfy
`c (aΛ k x y m) = Finsupp.mapRange.linearMap (aK k x y) (c m)` (hypothesis `hcoord`).

- `val t` is the underlying function of a section `t` of `sheafK`.
- `finite_support`: a locally finite family `s` of sections of `sheafK` over `V` (an element
  of `LocallyFiniteSum.submodule`) has only finitely many members nonzero at each point of
  `p⁻¹ V`. `familyAt s x : B →₀ W` collects their values at `x` (`familyAt_apply`), and
  `isLocallyConstant_familyAt` shows that it is locally constant in `x`. Near a point, only the
  members of a finite set can be nonzero, and each of these is constant near the point.
- `assemble c hcoord s` is the section `x ↦ c.symm (familyAt s x)` of `sheafΛ`
  (`assemble_apply`). Its transformation law follows from `hcoord`.
- `coordinate c hcoord g i` is the section `x ↦ c (g x) i` of `sheafK`, for a section `g` of
  `sheafΛ`.
- `isLocallyFinite_coordinate`: the coordinates of `g` form a locally finite family. This
  assumes that `p` is open (`hopen`) and surjective (`hsurj`), and that any two points of a
  fibre are related by some label (`horb : ∀ x x', p x = p x' → ∃ k, r k x x'`). Near
  `y = p x₀`, take an open set `O ∋ x₀` on which `g` is constant and the open set `p(O)`. Every
  point over `p(O)` is related to a point of `O`, so by `hcoord` its coordinates vanish outside
  the support of `c (g x₀)`.
- `sectionsEquiv V` is the `K`-linear isomorphism between the locally finite families over `V`
  and the sections of the restriction of scalars of `sheafΛ` over `V`, given by `assemble` and
  `coordinate`.
- `decomposition p r hr aK aΛ c hcoord hopen hsurj horb :
  LocallyFiniteSum.sheaf B (sheafK p r hr aK) ≅ res (sheafΛ p r hr aΛ)` is the resulting
  isomorphism of sheaves of `K`-modules (`decomposition_hom_app_apply`).

## Compatibility with a basis

Let `b` be a basis of `Λ` over `K` indexed by `B`, with
`c.symm (Finsupp.single i w) = b i • j w` (hypothesis `hsingle`).

- `hcoord_of`: `hcoord` follows from `ha` and `hsingle`, by induction over finitely supported
  families (`Finsupp.induction_linear`).
- `singleNat_comp_decomposition`: the inclusion of `sheafK` as the families supported at `i`
  (`CompactDirectSum.singleNat`), followed by `decomposition`, equals `toSheafΛ` followed by
  multiplication by `b i` (`CompactScalarExtension.smulEnd`). This is the hypothesis `he` of
  `CompactScalarExtension.nonempty_baseChange_linearEquiv` for `φ = toSheafΛ`.

## Provenance

This is an internal result supplying the hypotheses of the Library theorem
`CompactScalarExtension.nonempty_baseChange_linearEquiv` for descended locally constant
sheaves. Mathematically, a locally constant function with values in `Λ ⊗[K] W` is a locally
finite sum `∑ b_i ⊗ f_i` of locally constant `W`-valued functions, with coordinates taken in the
basis `b`. The transformation laws are compatible because the transformations on `M` are
`Λ`-linear extensions of those on `W`. Local finiteness on `Y` uses the orbit hypothesis
`horb`, since `p⁻¹ V` can have infinitely many components.
