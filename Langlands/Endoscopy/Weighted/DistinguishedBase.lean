import Langlands.Endoscopy.Weighted.SingleBaseOrbit
import Langlands.Endoscopy.Weighted.BaseCountTransfer
import Langlands.Endoscopy.StableOrbit.ParametrizationProof

/-! # The contribution of the distinguished rational class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard RationalLie GeometricLie StableOrbit LocalDuality MulAction
open scoped ValuativeRel CategoryTheory.MonObj
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

section Transporter
variable {Γ G X A : Type*} [Group Γ] [Group G] [CommGroup A]
  [MulAction Γ X] [MulAction G X] [MulDistribMulAction Γ G] [SMulDistribClass Γ G X]
  [MulDistribMulAction Γ A] {x : fixedPoints Γ X}

/-- The rational class containing the base point itself. -/
def LieClassPoints.origin (G : Type*) [Group G] [MulAction G X] [MulDistribMulAction Γ G]
    (x : fixedPoints Γ X) :
    RationalClasses G x :=
  rationalClass G x ⟨1, by rw [one_smul]; exact x.property⟩

theorem LieClassPoints.invariant_origin [TopologicalSpace Γ]
    (R : LieClassPoints G x) (hl : ∀ u : G, IsLocallyConstant (fun σ : Γ => σ • u))
    (e : isotropy G x →* A) (he : ∀ σ : Γ, ∀ a, e (σ • a) = σ • e a) :
    mapContinuousH1 e he (invariant G x hl (R.repr (origin G x))) = 1 := by
  let t : Transporter G x := ⟨1, by rw [one_smul]; exact x.property⟩
  obtain ⟨p, hp⟩ := StableOrbit.parametrization Γ G X x hl
  have ht : invariant G x hl (R.repr (origin G x)) = invariant G x hl t := by
    apply Subtype.ext
    exact (hp _).symm.trans ((congrArg (fun c => (p c).val.val) (R.class_repr _)).trans (hp t))
  rw [ht]
  apply Subtype.ext
  change (Quotient.mk _ (mapCocycle e he (transporterCocycle G x t)) : TwistedConjugacy.H1 Γ A) = 1
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  change e ((transporterCocycle G x t).val σ) = 1
  have hc : (transporterCocycle G x t).val σ = 1 := by
    apply Subtype.ext
    change (1 : G)⁻¹ * (σ • (1 : G)) = 1
    simp
  rw [hc, map_one]

end Transporter

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}
local notation "K" => SeparableClosure F

namespace LocalLieFamily
variable {C : LocalLevi π ρ S} (U : LocalLieFamily C e) (b : RegularParameter π ρ S)

/-- The rational class of the pinned representative. -/
def distinguished : LeviClasses (U.y b) := LieClassPoints.origin (Points K C.M) (extend K C.M (U.y b))

variable {U b}

theorem OrdinaryChart.character_distinguished {Z : ToralPoint D K} (A : U.OrdinaryChart b Z)
    (κ : fixedDual (torusAction F K A.T)) : A.character κ (U.distinguished b) = 1 := by
  rw [character, classWeight_eq]
  have h : classInvariant K C.M (U.y b) A.j A.hj (U.orbit b).A (U.distinguished b) = 1 :=
    (U.orbit b).A.invariant_origin (GaloisPoint.conjugate_isLocallyConstant F K C.M)
      (centralizerEquiv K C.M (U.y b) A.j A.hj).toMonoidHom
      (centralizerEquiv_smul K C.M (U.y b) A.j A.hj)
  rw [h, _root_.map_one, _root_.map_one]
  rfl

end LocalLieFamily

namespace RootInduction
variable {Δ : Type*} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient F Δ}
  (E : RootInduction ρ σ S M) (f : Δ →* Γ) {C : LocalLevi δ (σ.comp f) M}
  (U : LocalLieFamily C e) (b : RegularParameter δ (ρ.comp f) S)

omit [Finite Γ] in
theorem local_character_distinguished :
    (E.local_character f U b).choose (U.distinguished (E.localImage f b)) = 1 := by
  obtain ⟨Z, hz⟩ := toralOrbit_surjective S b.val
  obtain ⟨⟨A⟩, h⟩ := (E.local_character f U b).choose_spec Z hz
  obtain ⟨κ, hκ, _⟩ := h A
  rw [hκ]
  exact A.character_distinguished κ

omit [Finite Γ] in
/-- When both base counts come from a single integral orbit, the one on
the original side being distinguished, transfer holds with exponent zero. -/
theorem countTransfer_of_single (h : U.Normalized)
    {B : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩} (Y : B.AtPlace δ e)
    (ho : U.SingleBaseOrbit h.integral.pinning (E.localImage f b)
      (U.distinguished (E.localImage f b)))
    {c : LeviClasses (Y.U.y (B.restrict.map b))}
    (hi : Y.U.SingleBaseOrbit Y.normalized.integral.pinning (B.restrict.map b) c) :
    E.CountTransfer f U h Y b 0 := by
  have hy : Y.stableCount b = 1 := Y.U.baseCount_of_single Y.normalized.integral.pinning
    Y.normalized.standard _ (fun _ => 1) hi
  refine ⟨hy.trans_ne one_ne_zero, ?_⟩
  rw [U.baseCount_of_single h.integral.pinning h.standard _ _ ho,
    E.local_character_distinguished f U b, hy, pow_zero, one_mul]

end RootInduction
end Langlands.Endoscopy.Weighted
