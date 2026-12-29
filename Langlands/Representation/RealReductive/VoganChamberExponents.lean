import Langlands.Representation.RealReductive.VoganChamberHalfSums

/-! # Normalized split exponents of the two chamber lines -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive
open RealReductiveGroup ParabolicPair Module
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Evaluate a Cartan half-sum on an embedded split component when its
root spaces form the image of a complexified real nilradical. -/
theorem VoganCartan.positiveRho_map_nilradical (C : VoganCartan R)
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {D : RealReductiveGroup A H} (B : ParabolicPair D)
    (j : D.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra) (hi : Function.Injective j)
    {S : Set (Module.Dual ℂ C.complexLie)} (hf : S.Finite) (hr : ∀ α ∈ S, C.IsRoot α)
    (hu : B.complexNilradical.toSubmodule.map j.toLinearMap = C.rootSum S)
    (Y : B.splitPart) (X : C.complexLie)
    (he : j ((1 : ℂ) ⊗ₜ[ℝ] B.splitLieMap Y) = X.val) : C.positiveRho S X = (B.rho Y : ℂ) := by
  have hs : B.splitPart = (B.splitLieSubalgebra.toSubmodule ⊓ D.pSpace).map
      D.lieAlgebra.toSubmodule.subtype := by
    apply le_antisymm
    · exact fun y hy => ⟨⟨y,B.splitPart_le hy⟩,⟨hy,D.mem_pSpace.mpr (B.dagger_eq y hy)⟩,rfl⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact hy.1
  let U := B.complexNilradical.toSubmodule
  have ht : Set.MapsTo (splitAdComplex hs Y) U U := by
    rintro _ ⟨z,rfl⟩
    exact ⟨_,(splitAdComplex_baseChange hs Y z).symm⟩
  let a := (splitAdComplex hs Y).restrict ht
  let e : U ≃ₗ[ℂ] C.rootSum S :=
    (Submodule.equivMapOfInjective j.toLinearMap hi U).trans (LinearEquiv.ofEq _ _ hu)
  have htrace : LinearMap.trace ℂ _ (e.conj a) = 2 * C.positiveRho S X := by
    apply C.trace_rootSum hf hr
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply]
    change j ⁅(1 : ℂ) ⊗ₜ[ℝ] B.splitLieMap Y,y.val⁆ = ⁅X.val,j y.val⁆
    rw [LieHom.map_lie,he]
  have ht' : LinearMap.trace ℂ _ a = ((2 * B.rho Y : ℝ) : ℂ) :=
    trace_splitAdComplex_restrict_range hs Y ht
  rw [LinearMap.trace_conj',ht',Complex.ofReal_mul,Complex.ofReal_ofNat] at htrace
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) htrace.symm

namespace VoganCharacterData
variable (γ : VoganCharacterData R) (P : ParabolicPair R) (hp : P.splitPart = γ.cartan.ambientSplitLie)
local notation "C" => γ.cartan
local notation "Q" => γ.thetaParabolic
local notation "B" => γ.alignedPair P hp
local notation "S" => γ.splitFirst P hp
local notation "T" => γ.compactFirst P hp

/-- A split vector of the real parabolic viewed in the complex Cartan. -/
def splitCartanVector : P.splitPart →ₗ[ℝ] (C).complexLie :=
  (C).ofRealLinear.comp (P.splitToCartan hp)

theorem weight_splitCartanVector {ν : P.ComplexDual} (hv : γ.HasSplitExponent P.splitPart ν)
    (H : P.splitPart) : γ.weight (γ.splitCartanVector P hp H) = ν H :=
  (hv.choose_spec ⟨_,inclusion_mem_cartan_pSpace hp H⟩).1.symm

theorem alignedPositive_nilradical :
    (B).complexNilradical.toSubmodule.map (Q).levi.complexInclusion.toLinearMap =
      (C).rootSum (γ.alignedPositive P hp) := by
  rw [γ.map_complexNilradical_eq P hp (B) (Q).levi.complexInclusion (Q).leviInclusion_injective
    rfl γ.thetaLevi_range]
  apply congrArg (C).rootSum
  ext α
  constructor
  · rintro ⟨ha,h|h⟩
    · exact (ha.1.1 h).elim
    exact ⟨ha,h.2⟩
  · exact fun h => ⟨h.1,Or.inr ⟨h.1.1,h.2⟩⟩

theorem splitFirst_weight_split {ν : P.ComplexDual} (hv : γ.HasSplitExponent P.splitPart ν)
    (H : P.splitPart) : γ.polarizationWeight (S) (γ.splitCartanVector P hp H) = ν H + (P.rho H : ℂ) := by
  let X : (C).splitLie := ⟨_,inclusion_mem_cartan_pSpace hp H⟩
  rw [polarizationWeight,LinearMap.add_apply,γ.weight_splitCartanVector P hp hv H]
  apply congrArg (ν H + ·)
  refine (γ.splitFirst_rho_split P hp X).trans ?_
  have hu : P.complexNilradical.toSubmodule.map (LieHom.id : R.complexLieAlgebra →ₗ⁅ℂ⁆
      R.complexLieAlgebra).toLinearMap = (C).rootSum (γ.splitPositive P hp) := by
    change P.complexNilradical.toSubmodule.map LinearMap.id = _
    rw [Submodule.map_id,γ.complexNilradical_eq P hp]
  exact (C).positiveRho_map_nilradical P LieHom.id (fun _ _ h => h)
    (γ.finiteRoots.subset fun _ ha => ha.1) (fun _ ha => ha.1) hu H _ rfl

set_option maxHeartbeats 700000 in
theorem compactFirst_weight_split {ν : P.ComplexDual} (hv : γ.HasSplitExponent P.splitPart ν)
    (H : P.splitPart) : γ.polarizationWeight (T) (γ.splitCartanVector P hp H) = ν H + ((B).rho H : ℂ) := by
  let X : (C).splitLie := ⟨_,inclusion_mem_cartan_pSpace hp H⟩
  rw [polarizationWeight,LinearMap.add_apply,γ.weight_splitCartanVector P hp hv H]
  apply congrArg (ν H + ·)
  refine (γ.compactFirst_rho_split P hp X).trans ?_
  exact (C).positiveRho_map_nilradical (B) (Q).levi.complexInclusion (Q).leviInclusion_injective
    (γ.finiteRoots.subset fun _ ha => ha.1.1) (fun _ ha => ha.1.1)
    (γ.alignedPositive_nilradical P hp) H _ rfl
end VoganCharacterData
end Langlands.RealReductive
