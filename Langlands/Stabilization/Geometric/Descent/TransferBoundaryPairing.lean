import Langlands.Stabilization.Geometric.Descent.TransferBoundary
import Langlands.Stabilization.Geometric.Descent.ParameterAverage
import Langlands.Stabilization.Geometric.Descent.ParameterCocycle
import Langlands.Endoscopy.LocalDuality.TorusRestriction

/-! # Evaluation of the inverse boundary under torus duality -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois Langlands.ProfiniteCohomology
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Transfer

open Elliptic Elliptic.TorusHasseConnecting Elliptic.TorusShaGaloisNatural Singular
open GroupScheme.NumberFieldHasseKernel Elliptic.KerOneFiniteLevel

variable {F : Type} [Field F] [NumberField F]
    {R T D : CommGroupScheme (Spec (CommRingCat.of F))} {i : R ⟶ T} {p : T ⟶ D}

private theorem class_inv {Γ A : Type} [Group Γ] [TopologicalSpace Γ] [CommGroup A]
    [MulDistribMulAction Γ A] (z : TwistedConjugacy.Cocycle Γ A) (hz : IsLocallyConstant z.val) :
    lcClass (invCocycle z) hz.inv = (lcClass z hz)⁻¹ := rfl

private theorem point_inv {Γ A B : Type} [Group Γ] [CommGroup A] [CommGroup B]
    [MulDistribMulAction Γ B] (f : A →* B) (σ : Γ) (x : A) (u : B)
    (h : f x = u * (σ • u)⁻¹) : f (x⁻¹) = u⁻¹ * (σ • u⁻¹)⁻¹ := by
  rw [map_inv, h, mul_inv, smul_inv']

theorem IsBoundary.inv {b : FixedClasses D} {ν : TorusAdeleH1 F R}
    (h : IsBoundary i p b ν) : IsBoundary i p b⁻¹ ν⁻¹ := by
  obtain ⟨u, z, hz, hu, hc, he⟩ := h
  refine ⟨u⁻¹, invCocycle z, hz.inv, ?_, (class_inv z hz).trans (congrArg Inv.inv hc),
    fun σ => ?_⟩
  · exact (map_inv _ _).trans (congrArg Inv.inv hu)
  exact point_inv (quotMap i) σ (z.val σ) u (he σ)

/-- A sequence of tori for the connecting maps in §5. -/
structure TorusSequence (i : R ⟶ T) (p : T ⟶ D) : Prop where
  kernelTorus : IsTorus R.toGrp
  middleTorus : IsTorus T.toGrp
  quotientTorus : IsTorus D.toGrp
  mono : Mono (CommGroupScheme.groupHom i)
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (CommGroupScheme.groupHom i))
    (CommGroupScheme.groupHom p)

namespace TorusSequence

variable (S : TorusSequence i p)

abbrev red := S.quotientTorus.isConnectedReductive_of_fieldSplitting
abbrev mid := S.middleTorus.isConnectedReductive_of_fieldSplitting

/-- Restriction of a point of the dual middle torus to the dual of the kernel. -/
def restrict (s : dualCentreRep S.mid) :
    Multiplicative (cocharacterLattice ((CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).obj R)) →* ℂˣ :=
  let f := torusFundamentalMap F (AlgebraicClosure F) R S.kernelTorus T.toGrp S.mid
    (CommGroupScheme.groupHom i)
  ((show AlgebraicFundamentalGroup.fundamentalGroup F T.toGrp (AlgebraicClosure F) S.mid →ₗ[ℤ]
    Additive ℂˣ from s).comp f.toLinearMap).toAddMonoidHom.toMultiplicative

/-- The dual connecting relation uses the same sign as the cocycle of a
 descendant parameter. Only everywhere locally trivial classes occur. -/
def IsDualBoundary (κ : fixedDual (geometricAction F R)) (a : DualCentreSha S.red) : Prop :=
  ∃ (s : dualCentreRep S.mid) (z : cocycles (dualCentreRep S.red) 1),
    S.restrict s = κ.val ∧ cohomologyπ _ 1 z = a.val ∧
    ∀ σ, (dualCentreMap S.mid S.red (CommGroupScheme.groupHom p)).hom
      (val _ z σ) = s - (dualCentreRep S.mid).ρ σ s

/-- Adjointness of connecting maps in the Tate dualities. The arguments
 range over the entire fixed quotient and the entire dual boundary relation. -/
def Adjoint (e : TorusAdeleH1 F R ≃* (Components (geometricAction F R) →* ℂˣ))
    (B : NumberFieldHasseKernel F D.toGrp ≃ AddChar (DualCentreSha S.red) ℂ)
    [IsAffine D.toGrp.X.left] : Prop :=
  ∀ (b : FixedClasses D) (ν : TorusAdeleH1 F R) (k : NumberFieldHasseKernel F D.toGrp)
    (κ : fixedDual (geometricAction F R)) (a : DualCentreSha S.red),
    IsBoundary i p b ν → connecting D b = galoisClass D.toGrp k →
    S.IsDualBoundary κ a → (e ν (component _ κ) : ℂ) = B k a

variable [IsAffine D.toGrp.X.left] [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom]
    {e : TorusAdeleH1 F R ≃* (Components (geometricAction F R) →* ℂˣ)}
    {B : NumberFieldHasseKernel F D.toGrp ≃ AddChar (DualCentreSha S.red) ℂ}
    {κ : fixedDual (geometricAction F R)} {a : DualCentreSha S.red}
    {k : NumberFieldHasseKernel F D.toGrp}

/-- The inverse in (5.10) for the torus quotient. -/
theorem inverse_pairing (L : TorusLift i p) (h : S.Adjoint e B)
    (hk : L.projected = galoisClass D.toGrp k) (ha : S.IsDualBoundary κ a) :
    (e L.ν (component _ κ) : ℂ) = (B k a)⁻¹ := by
  have hb := L.boundary.inv
  rw [inv_inv] at hb
  have he := h L.d _ k κ a hb (L.connecting_d.trans hk) ha
  rw [map_inv, MonoidHom.inv_apply, Units.val_inv_eq_inv_val] at he
  exact inv_injective (he.trans (inv_inv _).symm)

end TorusSequence
end Langlands.Stabilization.Geometric.Descent.Transfer
