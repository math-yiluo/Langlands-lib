import Langlands.Endoscopy.Real.TemperedParameter.Presentation
import Langlands.Representation.RealReductive.CartanCuspidalParabolic
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof
import Langlands.Representation.RealReductive.LimitCentralExponential
import Langlands.Representation.RealReductive.InducedSplitCentralAction
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.Archimedean.GLCentralNegOne

/-! # Compact central directions in tempered presentations -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.Archimedean RealReductiveGroup
open Langlands.Endoscopy.Real.TemperedParameter
open private traceForm_eq_zero_of_mem_realKAlgebra from
  Langlands.Representation.RealReductive.CartanCuspidalParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
  {π : HilbertRepresentation.{v,w'} G} {ν : P.ComplexDual}

private theorem compact_cartan (C : Constituent P δ) :
    P.zeroLevi.identityComponent.IsCompactCartan C.cartan := by
  rcases C.limit with ⟨_,h⟩ | ⟨_,_,_,h⟩ <;> exact h.1

/-- Lift a compact direction central in the ambient algebra to the constituent Cartan. -/
def centralCartanLift (C : Constituent P δ) (X : R.lieAlgebra)
    (hk : X ∈ R.realKAlgebra) (hc : ∀ a : A, Commute (X : A) a) : C.cartan := by
  have hm : (X : A) ∈ P.zeroLevi.identityComponent.lieAlgebra := by
    rw [P.zeroLevi.identityComponent_lieAlgebra, P.mem_zeroLevi_lieAlgebra]
    refine ⟨X.property, fun H hH => ⟨(hc H).eq, ?_⟩⟩
    exact traceForm_eq_zero_of_mem_realKAlgebra (H := ⟨H,P.splitPart_le hH⟩)
      hk (R.mem_pSpace.mpr (P.dagger_eq H hH))
  let Y : P.zeroLevi.identityComponent.lieAlgebra := ⟨X,hm⟩
  refine ⟨Y, ?_⟩
  rw [← (compact_cartan C).1.self_normalizing]
  apply (C.cartan.mem_normalizer_iff Y).mpr
  intro Z _
  have he : ⁅Y, Z⁆ = 0 := Subtype.ext (sub_eq_zero.mpr (hc Z).eq)
  rw [he]
  exact C.cartan.zero_mem

private theorem central_exp (X : R.lieAlgebra) (hc : ∀ a : A, Commute (X : A) a) :
    R.exp X ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  have he : R.adjoint g X = X := by
    apply Subtype.ext
    rw [R.coe_adjoint_apply, ← (hc (R.toUnits g)).eq, mul_assoc, Units.mul_inv, mul_one]
  have h := R.exp_adjoint_eq g X
  rw [he] at h
  exact mul_inv_eq_iff_eq_mul.mp h.symm

private theorem central_rho {t : LieSubalgebra ℝ R.lieAlgebra} (Y : t)
    (hc : ∀ a : A, Commute (Y.val : A) a) (Δ : Set (t →ₗ[ℝ] ℂ))
    (hr : ∀ α ∈ Δ, R.IsRoot t α) : rho Δ Y = 0 := by
  have hz : Y.val ∈ LieAlgebra.center ℝ R.lieAlgebra := by
    apply (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra Y.val).mpr
    intro Z
    exact Subtype.ext (sub_eq_zero.mpr (hc Z).eq.symm)
  have hsum : (∑ᶠ α ∈ Δ, α) Y = 0 := by
    refine finsum_mem_induction (p := fun f : t →ₗ[ℝ] ℂ => f Y = 0) ?_ ?_ ?_
    · simp
    · intro f g hf hg
      rw [LinearMap.add_apply, hf, hg, add_zero]
    · exact fun α hα => R.root_apply_eq_zero_of_mem_center (hr α hα) Y hz
  rw [rho, LinearMap.smul_apply, hsum, smul_zero]

private theorem central_constituent (C : Constituent P δ) (Y : C.cartan)
    (hc : ∀ a : A, Commute (Y.val : A) a) (v : C.V) :
    δ.action (P.zeroLevi.identityComponent.exp Y.val).val v.val =
      Complex.exp (C.lam Y) • v.val := by
  let S := P.zeroLevi.identityComponent
  have : ConnectedSpace (Subgroup.connectedComponentOfOne P.zeroLeviSubgroup) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have he := central_exp (R := S) Y.val hc
  rcases C.limit with ⟨Δ,h⟩ | ⟨ms,bs,μ,h⟩
  · have hΔ := h.2.2.1
    have hs := h.hasCartanCentralAction Δ hΔ Y he v
    rw [LinearMap.sub_apply, central_rho Y hc Δ (fun _ => hΔ.isRoot), sub_zero] at hs
    exact congrArg Subtype.val hs
  · obtain ⟨ξ,_,hξ,ha⟩ := discreteSeriesParameterCentreAction S
      (S.zeroGroup_eq_top_of_isCompactCartan h.1) S.isInnerType_of_connectedSpace
      (compactCartanExponential S) (S.center_le_compactCartanSubgroup C.cartan) h
    have hv := ha ⟨_, he⟩ v
    rw [hξ Y _ rfl, LinearMap.sub_apply,
      central_rho Y hc (S.positiveRootsOfForm C.cartan C.lam) (fun _ hα => hα.1), sub_zero] at hv
    exact congrArg Subtype.val hv

private theorem central_induction (ν : P.ComplexDual) (m : P.zeroLeviSubgroup)
    (hm : m.val ∈ Subgroup.center G) {c : ℂ} (hd : δ.action m = c • 1) :
    P.normalizedInductionRep δ ν m.val = c • 1 := by
  apply P.ext_of_normalizedInductionEmbed δ ν
  intro F
  have ht : P.normalizedInductionTranslation δ ν m.val F = c • F := by
    apply Subtype.ext
    funext x
    rw [P.normalizedInductionTranslation_apply]
    let l : P.coverM (MonoidHom.id G) := ⟨m.val,m.property⟩
    have h := F.property.2 x l⁻¹ 0 1
    rw [P.coverA_id_zero, OneMemClass.coe_one, mul_one, mul_one, inv_inv,
      map_zero, map_zero, Complex.ofReal_zero, add_zero, neg_zero, Complex.exp_zero, one_smul] at h
    change F.val (x * m.val⁻¹) = δ.action m (F.val x) at h
    rw [← Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem hm) x, h, hd]
    rfl
  rw [P.normalizedInductionRep_embed, ht, map_smul]
  rfl

/-- A compact direction central in the ambient algebra acts through the unshifted
Harish-Chandra parameter of the constituent on the whole presentation. -/
theorem presentation_central (hp : IsPresentation π P δ ν) (C : Constituent P δ)
    (X : R.lieAlgebra) (hk : X ∈ R.realKAlgebra) (hc : ∀ a : A, Commute (X : A) a)
    (v : π.Space) :
    π.action (R.exp X) v = Complex.exp (C.lam (centralCartanLift C X hk hc)) • v := by
  let Y := centralCartanLift C X hk hc
  let S := P.zeroLevi.identityComponent
  let m := (S.exp Y.val).val
  have hm : m.val = R.exp X := by
    apply R.toUnits_injective
    change S.toUnits (S.exp Y.val) = _
    rw [S.toUnits_exp, R.toUnits_exp]
    rfl
  have hz : m.val ∈ Subgroup.center G := hm.symm ▸ central_exp X hc
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot C.ne_bot
  have hd : δ.action m = Complex.exp (C.lam Y) • 1 :=
    eq_smul_one_of_isTopologicallyIrreducible hp.1.1.isIrreducible
      (fun g => Subtype.ext (Subgroup.mem_center_iff.mp hz g.val).symm)
      hne (central_constituent C Y hc ⟨x,hx⟩)
  obtain ⟨e,he⟩ := hp.2.2
  apply e.injective
  rw [he, map_smul, ← hm]
  change P.normalizedInductionRep δ ν m.val (e v) = _
  rw [central_induction ν m hz hd]
  rfl

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
