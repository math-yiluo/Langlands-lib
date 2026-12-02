import Langlands.Correspondence.Laumon.FourierFiniteCycles
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing

/-!
# Stalks of the specialization triangle at a finite target point

Let `M` be a bounded constructible `ℚ̄_ℓ`-complex on `A' = 𝔸¹_k`, `κ` a finite field over `k`
and `a ∈ κ`, lying over the closed point `z` of `A'`. On the identity chart of the henselian
trait `S_a` of `A'` at `a`, the specialization triangle `Li^* ⟶ Ψ ⟶ Φ` of `M|_{S_a}` has two
vertices that are computed by `M` itself: the stalk at the geometric special point `s̄` of
`Li^*(M|_{S_a})` is the stalk of `M` at a geometric point over `z`, and that of the nearby
cycles `Ψ(M|_{S_a})` is the stalk of `M` at a geometric generic point of `A'`. The two
statements of this module record the dimensions of their cohomology modules.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Triangle

private theorem rightDerived_map_distinguished
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [Abelian.HasKInjectiveResolutions C]
    (G : C ⥤ D) [G.Additive] (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) :
    G.rightDerivedFunctor.mapTriangle.obj T ∈ distTriang _ :=
  G.rightDerivedFunctor.map_distinguished T hT

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}} {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ X)

/-- Apply the stalk coefficient functor to a triangle of complexes. -/
def pointStalkCoefficientTriangle
    (T : Triangle (DerivedCategory (Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))) :=
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.mapTriangle.obj
    ((R((toSpecZ (Spec (.of F)))_*⟦Λ⟧)).mapTriangle.obj
      ((L((x)^*⟦Λ⟧)).mapTriangle.obj T))

set_option maxHeartbeats 150000 in
/-- The stalk coefficient functor preserves distinguished triangles. -/
theorem pointStalkCoefficientTriangle_distinguished
    (T : Triangle (DerivedCategory (Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))))
    (hT : T ∈ distTriang _) : pointStalkCoefficientTriangle Λ x T ∈ distTriang _ := by
  have hPull := (L((x)^*⟦Λ⟧)).map_distinguished T hT
  have hPush := (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧)).map_distinguished _ hPull
  exact rightDerived_map_distinguished (condensedRingCoefficientSections Λ specZ) _ hPush

end Triangle

section Stalks

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] {κ : Type u} [Field κ] [Algebra k κ]
  (a : κ)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The pullback `M|_{S_a} = Lb^* M` of a complex on `A'` to the henselian trait `S_a` at the
finite target point `a`. -/
abbrev finiteTargetTraitComplex (M : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  L((finiteFourierTargetTrait k κ a)^*⟦Λ⟧).obj M.obj

/-- The `n`-th cohomology module of the stalk at the geometric special point `s̄` of the
restriction `Li^*(M|_{S_a})^nr` to the special fibre of the identity chart of `S_a`: the first
vertex of the specialization triangle. -/
abbrev finiteTargetSpecialStalkCohomology (M : Dᵇc((fourierLine k).left)⟦Λ⟧) (n : ℤ) :=
  pointStalkCohomology Λ (𝟙 (Spec (.of (endRing κ))))
    (L(((traitNearbyModel (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))).i)^*⟦Λ⟧).obj
      (strictChartPullback Λ (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
        (finiteTargetTraitComplex ℓ a M)))
    (finiteFourierTargetPoint κ) n

/-- The `n`-th cohomology module of the stalk at `s̄` of the nearby cycles `Ψ(M|_{S_a})` on the
identity chart of `S_a`: the second vertex of the specialization triangle. -/
abbrev finiteTargetNearbyStalkCohomology (M : Dᵇc((fourierLine k).left)⟦Λ⟧) (n : ℤ) :=
  pointStalkCohomology Λ (𝟙 (Spec (.of (endRing κ))))
    (chartNearbyCycles Λ (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
      (finiteTargetTraitComplex ℓ a M))
    (finiteFourierTargetPoint κ) n

end Stalks

/-- **The special stalk at a finite target point.** For a bounded constructible complex `M` on
`A'`, a finite field `κ` over `k`, `a ∈ κ` and the closed point `z` of `A'` under `a`, the
`n`-th cohomology module of the stalk at `s̄` of `Li^*(M|_{S_a})^nr` is a finite module over
`Γ(ℚ̄_ℓ)` of rank `dim (𝓗ⁿ M)_z̄`, the stalk dimension of `EulerPoincare`. -/
def FiniteTargetSpecialStalkStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (M : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (κ : Type u) [Field κ] [Fintype κ] [Algebra k κ] (a : κ)
    (z : (fourierLine k).left.finitePoints), z.1 = fourierBaseChangePoint k κ a →
    ∀ n : ℤ,
      Module.Finite (MonObj.Γ (Profinite.padicAlgClRingObj ℓ))
          (finiteTargetSpecialStalkCohomology ℓ a M n) ∧
        Module.finrank (MonObj.Γ (Profinite.padicAlgClRingObj ℓ))
            (finiteTargetSpecialStalkCohomology ℓ a M n) =
          stalkDimension k ℓ (fourierLine k) M n z

/-- **The nearby stalk at a finite target point.** For a bounded constructible complex `M` on
`A'`, a finite field `κ` over `k` and `a ∈ κ`, the `n`-th cohomology module of the stalk at `s̄`
of the nearby cycles `Ψ(M|_{S_a})` is a finite module over `Γ(ℚ̄_ℓ)` of rank `dim (𝓗ⁿ M)_η̄`, the
dimension of the generic geometric stalk of the `n`-th cohomology sheaf of `M`. -/
def FiniteTargetNearbyStalkStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (M : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (κ : Type u) [Field κ] [Fintype κ] [Algebra k κ] (a : κ) (n : ℤ),
      Module.Finite (MonObj.Γ (Profinite.padicAlgClRingObj ℓ))
          (finiteTargetNearbyStalkCohomology ℓ a M n) ∧
        Module.finrank (MonObj.Γ (Profinite.padicAlgClRingObj ℓ))
            (finiteTargetNearbyStalkCohomology ℓ a M n) =
          Module.finrank (PadicAlgCl ℓ)
            (genericStalk ℓ (fourierLine k).left (curveCohomologySheaf ℓ (fourierLine k).left M n))

end Langlands.Henniart.Laumon
