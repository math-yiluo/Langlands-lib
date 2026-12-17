import Langlands.AlgebraicGeometry.IndSchemePresentation.FixedFieldPoints
import Langlands.AlgebraicGeometry.IndSchemeTopologyProof
import Langlands.GroupScheme.FixedWeil.UnitExtension
import Langlands.GroupScheme.Loop.CosetComparisonProof
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import Langlands.CommutativeAlgebra.NormalizedCover.Proof
import Langlands.Ngo.LinearSpringer.BranchExtension
import StacksFrontier.RingTheory.DiscreteValuationRing.HenselianIntegralClosure

/-! # Constancy of loop classes for a fixed Weil restriction -/

noncomputable section
set_option autoImplicit false

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop
open IndSchemePresentation FixedWeil

variable {K : Type u} [Field K] {B : Type u} [CommRing B] [Algebra (PowerSeries K) B]
  {X : Type u} [AddCommGroup X] {W : Type v} [Group W]
  {ρ : W →* (B →ₐ[PowerSeries K] B)} {τ : W →* (X ≃ₗ[ℤ] X)}
  {H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}

/-- Over algebraically closed extensions, every Laurent unit on the cover
comes from the ground Laurent field up to an integral unit. -/
def LaurentUnitsDescend (K B : Type u) [Field K] [CommRing B] [Algebra (PowerSeries K) B] :
    Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L],
    let A := CommAlgCat.of K L
    FactorsUnits B ((restrict (CommRingCat.of K)).app A)
      ((punctured (CommRingCat.of K)).map (fromGround A))

private theorem integral_of_weil
    (e : H.affinePointFunctor ≅ pointFunctor ρ τ)
    (A : CommAlgCat.{u} K) (x : (loop (k := CommRingCat.of K) H).obj A)
    (h : e.hom.app _ x ∈ (FixedWeil.map ρ τ ((restrict (CommRingCat.of K)).app A)).range) :
    x ∈ integral (k := CommRingCat.of K) H A := by
  let i := (restrict (CommRingCat.of K)).app A
  obtain ⟨y, hy⟩ := h
  refine ⟨e.inv.app _ y, ?_⟩
  change H.affinePointFunctor.map i (e.inv.app _ y) = x
  have he := ConcreteCategory.congr_hom (e.inv.naturality i) y
  change e.inv.app _ (FixedWeil.map ρ τ i y) = _ at he
  rw [hy] at he
  exact he.symm.trans (ConcreteCategory.congr_hom (e.hom_inv_id_app _) x)

theorem LaurentUnitsDescend.ratio_integral [Module.Flat (PowerSeries K) B]
    (h : LaurentUnitsDescend K B) (e : H.affinePointFunctor ≅ pointFunctor ρ τ)
    (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L]
    (σ : L →ₐ[K] L) (x : (loop (k := CommRingCat.of K) H).obj (CommAlgCat.of K L)) :
    x⁻¹ * (loop (k := CommRingCat.of K) H).map (CommAlgCat.ofHom σ) x ∈
      integral (k := CommRingCat.of K) H (CommAlgCat.of K L) := by
  let k := CommRingCat.of K
  let A := CommAlgCat.of K L
  let f : A ⟶ A := CommAlgCat.ofHom σ
  let i := (restrict k).app A
  have hi : Function.Injective i := HahnSeries.ofPowerSeries_injective
  have hj : (punctured k).map (fromGround A) ≫ (punctured k).map f =
      (punctured k).map (fromGround A) := by
    rw [← Functor.map_comp, fromGround_comp]
  have ht := (h L).ratio_mem_range (extendUnit_injective hi)
    ((punctured k).map f) ((disc k).map f) ((restrict k).naturality f).symm hj (e.hom.app _ x)
  apply integral_of_weil e
  rw [map_mul, map_inv]
  have he := ConcreteCategory.congr_hom (e.hom.naturality ((punctured k).map f)) x
  change e.hom.app _ ((loop (k := k) H).map f x) = FixedWeil.map ρ τ _ (e.hom.app _ x) at he
  rw [he]
  exact ht

variable [Smooth H.X.hom] [IsAffineHom H.X.hom] [Module.Flat (PowerSeries K) B]

theorem LaurentUnitsDescend.fixedOnClosedFields
    (h : LaurentUnitsDescend K B) (e : H.affinePointFunctor ≅ pointFunctor ρ τ) :
    FixedOnClosedFields (grassmannian (k := CommRingCat.of K) H) := by
  intro L _ _ _ σ x
  obtain ⟨c, rfl⟩ := (fieldCosetComparison (k := CommRingCat.of K) H L (Or.inl inferInstance)).2 x
  let A := CommAlgCat.of K L
  let f : A ⟶ A := CommAlgCat.ofHom σ
  refine (ofCoset_natural (k := CommRingCat.of K) H f c).trans (congrArg _ ?_)
  symm
  induction c using Quotient.inductionOn with
  | _ g =>
    apply Quotient.sound
    change QuotientGroup.leftRel (integral (k := CommRingCat.of K) H A) g
      ((loop (k := CommRingCat.of K) H).map f g)
    rw [QuotientGroup.leftRel_apply]
    exact h.ratio_integral e L σ g

theorem LaurentUnitsDescend.constantOnDomains [IsAlgClosed K]
    (h : LaurentUnitsDescend K B) (e : H.affinePointFunctor ≅ pointFunctor ρ τ)
    (P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian H)) :
    ConstantOnDomains (grassmannian (k := CommRingCat.of K) H) :=
  (h.fixedOnClosedFields e).constantOnDomains P

theorem LaurentUnitsDescend.discrete [IsAlgClosed K]
    (h : LaurentUnitsDescend K B) (e : H.affinePointFunctor ≅ pointFunctor ρ τ)
    (P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian H))
    (hp : P.FiniteType) :
    letI := P.geometricTopology
    DiscreteTopology ((grassmannian (k := CommRingCat.of K) H).obj (CommAlgCat.of K K)) ∧
      P.dim = 0 := by
  have hf := (h.constantOnDomains e P).finite_stagePoints P hp
  obtain ⟨hd, _, he⟩ := (geometricTopology_spec P).2 hp hf
  exact ⟨hd, he ⟨Quotient.mk _ (ofLoop (k := CommRingCat.of K) H (A := CommAlgCat.of K K) 1)⟩⟩

end Langlands.GroupScheme.Loop

namespace Langlands.CommutativeAlgebra.NormalizedCover

open Stacks.DiscreteValuationRing.Ramification
open scoped TensorProduct

/-- Over a henselian DVR the normalization in an étale algebra is a finite
product of discrete valuation rings, hence a principal ideal ring. -/
theorem principal (R F C : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing C] [Algebra R C] [Algebra.Etale F (F ⊗[R] C)] :
    IsPrincipalIdealRing (algebra R F C) := by
  obtain ⟨I, _, L, _, _, e, h⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod F (F ⊗[R] C)).mp inferInstance
  let : ∀ i, Algebra R (L i) := fun i => Algebra.compHom (L i) (algebraMap R F)
  have : ∀ i, IsScalarTower R F (L i) := fun i => .of_algebraMap_eq fun _ => rfl
  have : ∀ i, Module.Finite F (L i) := fun i => (h i).1
  have : ∀ i, IsDiscreteValuationRing (integralClosure R (L i)) :=
    fun i => isDiscreteValuationRing_integralClosure R F (L i)
  let t := (e.restrictScalars R).mapIntegralClosure.trans (integralClosurePiEquiv R L)
  exact IsPrincipalIdealRing.of_surjective t.symm t.symm.surjective

end Langlands.CommutativeAlgebra.NormalizedCover

namespace Langlands.GroupScheme.Loop

open CommutativeAlgebra.NormalizedCover IndSchemePresentation
open scoped TensorProduct

theorem LaurentUnitsDescend.of_principal (hb : Ngo.LinearSpringer.BranchExtensionStatement.{u})
    (K B : Type u) [Field K] [IsAlgClosed K] [CommRing B] [Algebra (PowerSeries K) B]
    [Module.Finite (PowerSeries K) B] [Module.Free (PowerSeries K) B] [IsPrincipalIdealRing B] :
    LaurentUnitsDescend K B := by
  intro L _ _ _ A x
  have hm (M : Ideal B) (_ : M.IsMaximal) : ∃ p : B, M = Ideal.span {p} :=
    ⟨Submodule.IsPrincipal.generator M, (Ideal.span_singleton_generator M).symm⟩
  let f : LaurentSeries K →ₐ[PowerSeries K] LaurentSeries L :=
    { __ := laurentMap (k := CommRingCat.of K) (fromGround A)
      commutes' := fun y => laurentMap_coe (k := CommRingCat.of K) (fromGround A) y }
  obtain ⟨y, z, he⟩ := (hb K B hm L).2 f x
  exact ⟨y, z, Units.ext he⟩

theorem LaurentUnitsDescend.of_normalization (hb : Ngo.LinearSpringer.BranchExtensionStatement.{u})
    (K C : Type u) [Field K] [IsAlgClosed K] [CommRing C] [Algebra (PowerSeries K) C]
    [Module.Finite (PowerSeries K) C] [Module.Free (PowerSeries K) C]
    [Algebra.Etale (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] C)] :
    LaurentUnitsDescend K (algebra (PowerSeries K) (LaurentSeries K) C) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := normalization (PowerSeries K) (LaurentSeries K) C
  let := principal (PowerSeries K) (LaurentSeries K) C
  exact of_principal hb _ _

end Langlands.GroupScheme.Loop
