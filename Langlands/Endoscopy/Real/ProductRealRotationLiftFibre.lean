import Langlands.Endoscopy.Real.ProductRealRotationInvolution
import Langlands.Endoscopy.Real.ProductRealRotationExtendedTransform
import Langlands.Endoscopy.Real.StableExtensionFibreProof

/-! # The extension fibre of an oriented row -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive _root_.InnerProductSpace

universe u v w r
variable {G : Type v} [Group G] [TopologicalSpace G]
  {α : ℤˣ →* MulAut G} {π : HilbertRepresentation.{v,w} G}

namespace UnitaryLift

private theorem character_sign (ν : ℤˣ →* ℂˣ) (a : ℤˣ) :
    (ν a).val = 1 ∨ (ν a).val = -1 := by
  apply mul_self_eq_one_iff.mp
  rw [← Units.val_mul,← map_mul,Int.units_mul_self,map_one,Units.val_one]

/-- Twist the extension by a character of the two components. -/
def twist (U : UnitaryLift α π) (ν : ℤˣ →* ℂˣ) : UnitaryLift α π where
  action := {
    toFun := fun p => (ν p.right).val • U.action p
    map_one' := by simp
    map_mul' := by
      intro p q
      simp only [mul_right,map_mul,Units.val_mul,smul_mul_smul_comm] }
  restrict := by
    apply MonoidHom.ext
    intro g
    change (ν 1).val • U.action (inl g) = _
    rw [map_one,Units.val_one,one_smul]
    exact DFunLike.congr_fun U.restrict g
  continuous := by
    have hc : Continuous (fun a : ℤˣ => (ν a).val) := continuous_of_discreteTopology
    change Continuous (fun p : (G ⋊[α] ℤˣ) × π.Space =>
      (ν p.1.right).val • U.action p.1 p.2)
    exact (hc.comp ((SemidirectProduct.continuous_right α).comp continuous_fst)).smul U.continuous
  unitary := by
    intro p x y
    change ⟪(ν p.right).val • U.action p x, (ν p.right).val • U.action p y⟫_ℂ = _
    rcases character_sign ν p.right with h|h <;> simp [h,U.unitary]

end UnitaryLift

namespace Frame

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

variable [IsTopologicalGroup G] {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)}
  {k : s.I → ℕ} {C : Chamber s k} {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {R : RealReductiveGroup A G}
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s}
  {μ : Measure R.zeroGroup} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  (Y : FullSigns hn φ C) (X : F.OrientedClasses.{u,v,w} μ φ) (U : UnitaryLift α X.out.val)

local notation "q" => parameterComponent φ.toFull
local notation "L" => ComponentExtension q (extensionLabel Y z X)

/-- Assign to each extension label the twist of a fixed lift by the component
character of the corresponding elliptic torus extension. -/
def labelledLift (Y : FullSigns hn φ C) (z : PairSigns m)
    (X : F.OrientedClasses.{u,v,w} μ φ) (U : UnitaryLift α X.out.val)
    (ρ : ComponentExtension (parameterComponent φ.toFull) (extensionLabel Y z X)) :
    HilbertRepresentation.{v,w} (G ⋊[α] ℤˣ) :=
  (U.twist (extensionEquiv Y z X ρ).component).rep

theorem labelledLift_matches : MatchesUpToEquivalence (labelledLift Y z X U) := by
  intro ρ ν
  refine ⟨ContinuousLinearEquiv.refl ℂ X.out.val.Space,fun p x => ?_⟩
  change ((extensionEquiv Y z X (ρ.twist ν)).component p.right).val • U.action p x =
    (ν p.right).val • ((extensionEquiv Y z X ρ).component p.right).val • U.action p x
  have hν : (extensionEquiv Y z X (ρ.twist ν)).component p.right =
      (extensionEquiv Y z X ρ).component p.right * ν p.right :=
    extensionEquiv_twist (z := z) Y X ρ ν 1 p.right
  rw [hν,Units.val_mul,mul_comm,mul_smul]

theorem labelledLift_packet (ρ : L) : IsPacketExtension X.out.val (labelledLift Y z X U) ρ
    (U.twist (extensionEquiv Y z X ρ).component).action :=
  ⟨(U.twist _).restrict,ContinuousLinearEquiv.refl ℂ X.out.val.Space,fun _ _ => rfl⟩

variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) [μ.IsHaarMeasure] {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hφ : φ.Stable)
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (ha : MarkingAction F hn z α)

include hP hind h hx hφ M E ha in
theorem labelledLift_fibre : HasStableExtensionFibre X.out.val (labelledLift Y z X U) := by
  let : CommGroup (fullParameterCentralizer φ.toFull) :=
    { (inferInstance : Group (fullParameterCentralizer φ.toFull)) with
      mul_comm := fun a b => Y.equiv.symm.injective (by rw [map_mul,map_mul,mul_comm]) }
  let : Finite (fullParameterCentralizer φ.toFull) := Finite.of_equiv _ Y.equiv.toEquiv
  have hq : Function.Surjective (q) := fun a => ⟨Y.equiv (1,a),Y.component (1,a)⟩
  have hi := (oriented_discreteTerm X).irreducible
  have hu := (oriented_discreteTerm X).unitary (compact_zeroGroup hc ht)
  refine stableExtensionFibre (-1 : ℤˣ) (by decide) Int.units_eq_one_or α ha.continuous (q) hq _ _
    hi hu (oriented_intertwiner (C := C) hc ht hP hind h hx hφ M E ha X) _ ?_ ?_
    (labelledLift_matches Y X U)
  · intro ρ
    let V := U.twist (extensionEquiv Y z X ρ).component
    exact ⟨V.irreducible hi,V.unitary⟩
  · intro ρ
    refine ⟨LinearIsometry.id,fun g x => ?_⟩
    exact DFunLike.congr_fun (DFunLike.congr_fun
      (U.twist (extensionEquiv Y z X ρ).component).restrict.symm g) x

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
