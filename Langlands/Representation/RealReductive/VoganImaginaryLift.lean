import Langlands.Representation.RealReductive.VoganMixedRoots
import Langlands.Representation.RealReductive.CartanLeviRoots

/-! # Extending weights from the compact Cartan of the zero Levi -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R)
local notation "j" => P.zeroLeviRealization.complexInclusion
local notation "hz" => Langlands.RealReductive.zeroLeviLieAlgebra

theorem zeroLeviComplex_eq (Y : P.zeroLevi.complexLieAlgebra) :
    (j) Y = P.zeroLeviComplexInclusion hz Y := by
  induction Y using TensorProduct.inductionOn with
  | add _ _ h k => erw [map_add,map_add,h,k]
  | tmul c X =>
    rw [P.zeroLeviComplexInclusion_tmul]
    have he : P.zeroLeviLieHomInclusion hz X = P.zeroLeviRealization.lieInclusion X :=
      Subtype.ext (P.coe_zeroLeviLieInclusion hz X)
    rw [he]; rfl

theorem zeroLeviComplex_injective : Function.Injective (j) := by
  intro X Y he
  erw [P.zeroLeviComplex_eq,P.zeroLeviComplex_eq] at he
  exact P.zeroLeviComplexInclusion_injective hz he

theorem split_lie_zeroLeviComplex (H : R.lieAlgebra) (hH : (H : A) ∈ P.splitPart)
    (Y : P.zeroLevi.complexLieAlgebra) : ⁅(1 : ℂ) ⊗ₜ[ℝ] H, (j) Y⁆ = 0 := by
  induction Y using TensorProduct.inductionOn with
  | add X Z h k =>
    erw [map_add]
    exact (lie_add ((1 : ℂ) ⊗ₜ[ℝ] H : R.complexLieAlgebra) ((j) X) ((j) Z)).trans
      ((congrArg₂ (· + ·) h k).trans (add_zero _))
  | tmul c X =>
    have he : ⁅H,P.zeroLeviRealization.lieInclusion X⁆ = 0 := by
      apply Subtype.ext
      exact sub_eq_zero.mpr (((P.mem_zeroLevi_lieAlgebra.mp X.2).choose_spec _ hH).1.symm)
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] H,c ⊗ₜ[ℝ] P.zeroLeviRealization.lieInclusion X⁆ = _
    rw [LieAlgebra.ExtendScalars.bracket_tmul,he,TensorProduct.tmul_zero]
end ParabolicPair

namespace VoganCharacterData.CuspidalPresentation
variable {γ : VoganCharacterData R} {P : ParabolicPair R} (D : CuspidalPresentation.{u,v,w} γ P)
local notation "C" => γ.cartan
local notation "j" => P.zeroLeviRealization.complexInclusion
local notation "W" => Module.Dual ℂ γ.cartan.complexLie
local notation "V" => Module.Dual ℂ D.cartan.complexLie

theorem inclusion_injective : Function.Injective D.inclusion := by
  intro X Y he
  apply Subtype.ext
  apply P.zeroLeviComplex_injective
  rw [← D.inclusion_eq,← D.inclusion_eq,he]

theorem local_projection (H : D.cartan.complexLie) : D.cartan.compactProjection H = H := by
  induction H using D.cartan.complexLie_induction with
  | mem X => exact D.cartan.compactProjection_of_compact ⟨X,X.2,D.compact X.2⟩
  | zero => exact map_zero _
  | add _ _ hx hy => rw [map_add,hx,hy]
  | smul _ _ hx => rw [map_smul,hx]

theorem compact_inclusion (H : D.cartan.complexLie) :
    (C).compactProjection (D.inclusion H) = D.inclusion H := by
  induction H using D.cartan.complexLie_induction with
  | mem X =>
    let Y : (C).compactLie := ⟨_,D.compactLie.le (Submodule.mem_map_of_mem X.property)⟩
    have he : D.inclusion (D.cartan.ofReal X) = (C).ofReal ⟨Y,Y.2.1⟩ :=
      Subtype.ext (D.inclusion_eq _)
    rw [he]; exact (C).compactProjection_of_compact Y
  | zero => rw [map_zero,map_zero]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul _ _ hx => rw [map_smul,map_smul,hx]

theorem lift_compact (X : (C).lie) (hX : X.val ∈ R.realKAlgebra) :
    ∃ Y : D.cartan.complexLie, D.inclusion Y = (C).ofReal X := by
  obtain ⟨Y,hY,he⟩ := D.compactLie.ge (show X.val ∈ (C).compactLie from ⟨X.2,hX⟩)
  refine ⟨D.cartan.ofReal ⟨Y,hY⟩,Subtype.ext ?_⟩
  rw [D.inclusion_eq]
  change (1 : ℂ) ⊗ₜ[ℝ] (P.zeroLeviRealization.lieInclusion Y) = (1 : ℂ) ⊗ₜ[ℝ] X.val
  exact congrArg (fun Z : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Z) he

/-- Extension to the full Cartan by zero on the split part. -/
def extendWeight : (V) →ₗ[ℂ] W := (D.inclusion.leftInverse.comp (C).compactProjection).dualMap

theorem extendWeight_inclusion (β : V) (Y : D.cartan.complexLie) :
    D.extendWeight β (D.inclusion Y) = β Y := by
  change β (D.inclusion.leftInverse ((C).compactProjection (D.inclusion Y))) = _
  rw [D.compact_inclusion,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr D.inclusion_injective)]

theorem extendWeight_split (β : V) (X : (C).splitLie) :
    D.extendWeight β ((C).ofReal ⟨X,X.2.1⟩) = 0 := by
  change β (D.inclusion.leftInverse ((C).compactProjection _)) = _
  rw [(C).compactProjection_of_split X,map_zero,map_zero]

theorem extendWeight_restrict {α : W} (ha : (C).IsImaginaryRoot α) :
    D.extendWeight (α.comp D.inclusion) = α := by
  apply (C).restrictWeight_bijective.1
  apply LinearMap.ext
  intro X
  obtain ⟨K,S,hK,hS,rfl⟩ := exists_cartan_compact_add_split (C).thetaStable X
  rw [map_add,map_add]
  change D.extendWeight (α.comp D.inclusion) ((C).ofReal K) + D.extendWeight (α.comp D.inclusion) ((C).ofReal S) =
    α ((C).ofReal K) + α ((C).ofReal S)
  obtain ⟨Y,e⟩ := D.lift_compact K hK
  rw [← e,D.extendWeight_inclusion,D.extendWeight_split _ ⟨S,S.2,hS⟩,ha.2 ⟨S,S.2,hS⟩]; rfl

variable (hp : P.splitPart = γ.cartan.ambientSplitLie)

include hp in
theorem map_mem_rootSpace {β : V} {Y : P.zeroLevi.complexLieAlgebra} (hy : Y ∈ D.cartan.rootSpace β) :
    (j) Y ∈ (C).rootSpace (D.extendWeight β) := by
  rw [(C).rootSpace_eq,R.mem_cartanRootSpace]
  intro X
  obtain ⟨K,S,hK,hS,rfl⟩ := exists_cartan_compact_add_split (C).thetaStable X
  rw [map_add]
  change ⁅((C).ofReal (K + S)).val,(j) Y⁆ =
    (D.extendWeight β ((C).ofReal K) + D.extendWeight β ((C).ofReal S)) • (j) Y
  have hs : (S.val : A) ∈ P.splitPart := hp.ge (Submodule.mem_map_of_mem
    (show S.val ∈ (C).splitLie from ⟨S.2,hS⟩))
  have he : ⁅((C).ofReal S).val,(j) Y⁆ = 0 := P.split_lie_zeroLeviComplex S.val hs Y
  obtain ⟨Z,hz⟩ := D.lift_compact K hK
  erw [show (C).ofReal (K + S) = (C).ofReal K + (C).ofReal S from map_add (C).ofRealLinear K S,
    Submodule.coe_add,add_lie,he,add_zero,D.extendWeight_split _ ⟨S,S.2,hS⟩,add_zero,
    ← hz,D.extendWeight_inclusion,D.inclusion_eq,← LieHom.map_lie,hy Z,map_smul]

theorem restrict_mem_rootSpace {α : W} {Y : P.zeroLevi.complexLieAlgebra}
    (hy : (j) Y ∈ (C).rootSpace α) : Y ∈ D.cartan.rootSpace (α.comp D.inclusion) := by
  intro H
  apply P.zeroLeviComplex_injective
  erw [LieHom.map_lie,map_smul,← D.inclusion_eq,hy (D.inclusion H)]
  rfl

include hp in
theorem extendWeight_imaginary {β : V} (hb : D.cartan.IsRoot β) :
    (C).IsImaginaryRoot (D.extendWeight β) := by
  refine ⟨⟨?_,?_⟩,D.extendWeight_split β⟩
  · intro h
    exact hb.1 (LinearMap.ext fun X => (D.extendWeight_inclusion β X).symm.trans (LinearMap.congr_fun h _))
  · obtain ⟨Y,hY,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb.2
    rw [Submodule.ne_bot_iff]
    exact ⟨_,D.map_mem_rootSpace hp hY,fun e => hn (P.zeroLeviComplex_injective
      (e.trans (map_zero (j)).symm))⟩

include hp in
theorem lift_imaginary {α : W} (ha : (C).IsImaginaryRoot α) {Y : R.complexLieAlgebra}
    (hY : Y ∈ (C).rootSpace α) : ∃ Z ∈ D.cartan.rootSpace (α.comp D.inclusion), (j) Z = Y := by
  have hi : R.IsImaginaryCartanRoot (C).lie ((C).restrictWeight α) := by
    refine ⟨((C).isRoot_iff α).mp ha.1,fun X => ?_⟩
    obtain ⟨K,S,hK,hS,rfl⟩ := exists_cartan_compact_add_split (C).thetaStable X
    rw [map_add,Complex.add_re,show (C).restrictWeight α S = 0 from ha.2 ⟨S,S.2,hS⟩,
      Complex.zero_re,add_zero]
    exact ha.1.re_eq_zero ⟨K,K.2,hK⟩
  rw [(C).rootSpace_eq] at hY
  obtain ⟨Z,hZ⟩ := P.exists_zeroLeviComplexInclusion_eq Langlands.RealReductive.zeroLeviLieAlgebra
    (C).thetaStable hp hi hY
  rw [← P.zeroLeviComplex_eq] at hZ
  refine ⟨Z,D.restrict_mem_rootSpace ?_,hZ⟩
  rw [hZ,(C).rootSpace_eq]; exact hY

include hp in
theorem restrict_isRoot {α : W} (ha : (C).IsImaginaryRoot α) : D.cartan.IsRoot (α.comp D.inclusion) := by
  refine ⟨fun he => ha.1.1 (by rw [← D.extendWeight_restrict ha,he,map_zero]),?_⟩
  obtain ⟨Y,hY,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha.1.2
  obtain ⟨Z,hZ,rfl⟩ := D.lift_imaginary hp ha hY
  rw [Submodule.ne_bot_iff]
  exact ⟨Z,hZ,fun e => hn (by rw [e]; exact map_zero (j))⟩

include hp in
theorem inclusion_coroot {β : V} {H : D.cartan.complexLie} (hh : D.cartan.IsCoroot β H) :
    (C).IsCoroot (D.extendWeight β) (D.inclusion H) := by
  obtain ⟨he,Y,hy,Z,hz,h⟩ := hh
  refine ⟨(D.extendWeight_inclusion β H).trans he,_,D.map_mem_rootSpace hp hy,(j) Z,?_,?_⟩
  · rw [← map_neg]; exact D.map_mem_rootSpace hp hz
  · erw [D.inclusion_eq,h,LieHom.map_lie]
end VoganCharacterData.CuspidalPresentation
end Langlands.RealReductive
