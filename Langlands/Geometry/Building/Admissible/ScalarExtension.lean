import Langlands.Geometry.Building.SplitApartmentGaloisFixedPoint
import Langlands.Geometry.Building.IntegerValuationBuildingMetricReduction
import Langlands.Geometry.Metric.KPDefinitions

/-!
# Extension of scalars along a finite Galois extension (KP 7.9.2)

KP §7.9 work over a Henselian field `k` with a discrete valuation, which need not be normalized,
and use on a finite extension `ℓ` of `k` the unique extension of that valuation without
renormalizing it. This module uses integer-valued valuations instead. The setting it is designed
for is: `k` is Henselian with normalized discrete valuation `v` (the normalization is this
module's convention), `ℓ/k` is a finite Galois extension, `vℓ` is the normalization of the unique
extension of `v` to `ℓ`, and `e` is the ramification index of `ℓ/k`, so that `vℓ(a) = v(a)^e`
for `a ∈ k`; `G` is quasi-split connected reductive, `S` is its maximal split torus and `T ⊇ S`
is a maximal torus split by `ℓ`. In this setting KP 7.9.2 embeds `B(G)` into `B(G_ℓ)`, and the
predicate `IsGaloisScalarExtension` characterizes that embedding.

The building data `B : IntegerValuationBuildingData v G` bundle that `G` is connected reductive,
that `S` is a maximal split torus of `G`, the apartment class of `S` for the order of `v`, the
centralizer of `S` and its compatibility with that class. The fields, the valuations `v` and
`vℓ`, the factor `e`, the torus `T` and the apartment class `D` of `T_ℓ` are separate
parameters, and the definitions impose none of the remaining conditions of the setting on them:
`ℓ` is any field with a `k`-algebra structure, and the fixedness condition quantifies over all
`k`-algebra automorphisms of `ℓ`. Outside the setting the predicate can be unsatisfiable, for
instance when `vℓ` is not invariant under these automorphisms.

* `scalarExtensionDirection ℓ s : V(S) → V(T_ℓ)`: the linear map induced by `s : S → T` and base
  change of cocharacters.
* `IsGaloisScalarExtension ℓ vℓ t B s D e θ`: `θ : B(G) → B(G_ℓ)` is `G(k)`-equivariant and maps
  the apartment `A(S)` affinely into the apartment `A(T_ℓ)` of `D`, with linear part induced on
  the reduced translation spaces by `e · (V(S) → V(T_ℓ))`, and every image point of `A(S)` is
  fixed by every `k`-algebra automorphism of `ℓ`. The predicate does not require the image to be
  the whole fixed apartment; in the finite Galois setting above, KP 7.9.2 states that the image
  is the set of `Gal(ℓ/k)`-fixed points of `A(T_ℓ)`.
* `KPApartmentData.IsRootDistanceMetric D m`: every translated apartment chart of the reduced
  building of `D` is an isometry from the root distance.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

section Direction

variable {k : Type u} [Field k] (ℓ : Type u) [Field ℓ] [Algebra k ℓ]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "b" => algebraBaseMap k ℓ

/-- The linear map `V(S) → V(T_ℓ)` induced by `s : S → T` followed by base change of
cocharacters from `T` to `T_ℓ = T ×_k ℓ`. -/
def scalarExtensionDirection (s : S ⟶ T) :
    V S →ₗ[ℝ] V ((CommGroupScheme.baseChange b).obj T) :=
  ((cocharacterLattice.baseChange b T).toIntLinearMap.baseChange ℝ).comp (cocharacterMapReal s)

open TensorProduct in
variable {ℓ} in
theorem scalarExtensionDirection_tmul (s : S ⟶ T) (r : ℝ)
    (ν : cocharacterLattice S) :
    scalarExtensionDirection ℓ s (r ⊗ₜ[ℤ] ν) =
      r ⊗ₜ[ℤ] cocharacterLattice.baseChange b T (ν ≫ s) := by
  simp only [scalarExtensionDirection, LinearMap.comp_apply, cocharacterMapReal_tmul,
    LinearMap.baseChange_tmul]
  rfl

end Direction

section Embedding

variable {k : Type u} [Field k] (ℓ : Type u) [Field ℓ] [Algebra k ℓ]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ)))
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} (t : T.toGrp ⟶ G)

local notation "b" => algebraBaseMap k ℓ
local notation "T_ℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "G_ℓ" => baseChanged k ℓ G
local notation "t_ℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) t

private instance scalarExtensionAffine : IsAffineHom (G_ℓ).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

variable [Mono (CategoryTheory.Functor.map
    (GroupScheme.baseChange (algebraBaseMap k ℓ)) t).hom.hom.left]

/-- KP 7.9.2 for a finite Galois extension `ℓ/k`: `θ : B(G) → B(G_ℓ)` is the extension-of-scalars
embedding. Here `s : S → T` includes the maximal split torus `S` of `B` into the torus `T`, `D` is
an apartment class of `T_ℓ` for the valuation `vℓ` of `ℓ`, and the linear part on `A(S)` is `e`
times the natural map `V(S) → V(T_ℓ)`.

The fixedness condition requires every image point of `A(S)` to be fixed by every `k`-algebra
automorphism of `ℓ`; it does not require the image to be the whole fixed apartment. The predicate
characterizes the KP embedding when `k` is Henselian with normalized discrete valuation `v`, `G`
is quasi-split, `T` is a maximal torus, `ℓ/k` is finite Galois and splits `T`, `vℓ` is the
normalization of the unique extension of `v` and `e` is the ramification index. Apart from what
`B` bundles (connected reductivity of `G`, maximal splitness of `S`, the centralizer
compatibility), the definition takes these data as parameters without these properties; `ℓ` is
any field with a `k`-algebra structure. -/
structure IsGaloisScalarExtension (B : IntegerValuationBuildingData v G) (s : B.S ⟶ T)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ)) (e : ℕ)
    (θ : B.ReducedBuilding → D.ReducedBuilding) : Prop where
  /-- `s` factors the inclusion of `S` through `T`. -/
  comp_eq : CommGroupScheme.groupHom s ≫ t = B.i
  /-- `θ(g · y) = g · θ(y)` for `g ∈ G(k) ⊆ G_ℓ(ℓ)`. -/
  equivariant : ∀ (g : rationalPoints G) (y : B.ReducedBuilding),
    θ (g • y) = rationalExtend k ℓ G g • θ y
  /-- On `A(S)`, `θ` is an affine map into `A(T_ℓ)` whose linear part is induced on the reduced
  translation spaces by `e · (V(S) → V(T_ℓ))`, and each of its values is fixed by every
  `k`-algebra automorphism of `ℓ` (the elements of `Gal(ℓ/k)` when `ℓ/k` is Galois). -/
  apartment : ∃ α : B.Apartment → D.Apartment,
    (∀ x : B.Apartment, θ (B.apartmentMap x) = D.apartmentMap (α x)) ∧
    (∀ (x : B.Apartment) (w : V B.S),
      α ((rootAnnihilator B.i).mkQ w +ᵥ x) =
        (rootAnnihilator t_ℓ).mkQ ((e : ℝ) • scalarExtensionDirection ℓ s w) +ᵥ α x) ∧
    ∀ (x : B.Apartment) (σ : ℓ ≃ₐ[k] ℓ),
      RootFunctionFamily.galoisAction k ℓ T G σ (α x).val = (α x).val

end Embedding

namespace KPApartmentData

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] {ω : kˣ → ℝ}

/-- A metric on the reduced building of `D` for which every translated apartment chart
`x ↦ g · x` of `A(S)` is an isometry from the root distance `KPApartmentData.rootDistance`. -/
def IsRootDistanceMetric (D : KPApartmentData i ω) (m : MetricSpace D.ReducedBuilding) : Prop :=
  ∀ (g : rationalPoints G) (x y : D.Apartment),
    m.dist (g • D.apartmentMap x) (g • D.apartmentMap y) = D.rootDistance x y

end KPApartmentData

end Langlands.Geometry.Building
