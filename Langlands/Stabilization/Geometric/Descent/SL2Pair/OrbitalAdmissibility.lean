import Langlands.Stabilization.Geometric.Descent.OrbitAdmissibility
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Orbital
import Langlands.Stabilization.Geometric.Descent.CentralSemisimple
import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks

/-! # The admissible noncentral orbital index for a quarter turn and a shear -/

noncomputable section

universe u

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme

namespace Langlands.Stabilization.Geometric.Descent

set_option backward.isDefEq.respectTransparency false

section

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

theorem RationalOrbit.centralSection_of_mem (a : RationalOrbit ζ S) {p : G.Points S}
    (hp : p ∈ a.semisimpleClass.val) (v : S) (hc : CentralSection (p.2 v)) :
    CentralSection (G.rationalAt S a.i a.s v) := by
  obtain ⟨z, h, rfl⟩ := hp
  let j := G.indices S a.i
  let C := (G.localGroup v.val).component (j v)
  let x := G.rationalAt S a.i a.s v
  have hz : Z.embedAt S j z v ∈ (center C.G).carrier (Over.mk (𝟙 _)) :=
    (Z.localTorus v.val).central (j v) _ (z v)
  have hx : CentralSection (h.val v * x * (h.val v)⁻¹) := by
    exact ((center C.G).carrier _).mul_mem_cancel_left hz |>.mp hc
  exact hx.of_isConj (isConj_iff.mpr ⟨h.val v, rfl⟩).symm

theorem centralPoint_of_mem_Γunip {g : D.Γ} (hu : g ∈ D.Γunip)
    {p : G.Points S} (hp : p ∈ (D.semisimple g).val) : CentralPoint p := by
  obtain ⟨z, hz⟩ := (GlobalCentralTorus.isIdentityClass_iff_mem_range hp).mp hu
  intro v
  rw [← hz]
  exact (Z.localTorus v.val).central (p.1 v) _ (z v)

end

namespace SL2Pair

theorem gammaOrbit_noncentral (F : Type u) [Field F] [NumberField F]
    (h : Hilbert90Statement.{u}) (hr : RestrictedProductStatement.{u})
    (S : Finset (Place F)) (hj : JordanStatement.{u})
    (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    {p : (globalGroup F h hr).Points S}
    (hp : p ∈ (gammaOrbit F h hr S hj harch).semisimpleClass.val) (v : S) :
    ¬ CentralSection (p.2 v) := by
  intro hc
  have hx := (gammaOrbit F h hr S hj harch).centralSection_of_mem hp v hc
  change CentralSection ((componentLocalization F (AtPlace F v.val)).onPoints (c F)) at hx
  rw [localization_onPoints, changeSection_c] at hx
  apply (hj (AtPlace F v.val)).2.2.2.2.1
  exact Subgroup.mem_center_iff.mpr fun y => (commute_of_mem_center hx y).eq.symm

variable (h : Hilbert90Statement.{0}) (hr : RestrictedProductStatement.{0})
    (S : Finset (Place ℚ)) (hj : JordanStatement.{0})
    (harch : ∀ w : InfinitePlace ℚ, Sum.inl w ∈ S)
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)

/-- The orbital index of the quarter turn and shear before imposing the dyadic condition. -/
def gammaIndex : D.Γ := D.orbital (gammaOrbit ℚ h hr S hj harch).orbitalClass

theorem gammaIndex_admissible_iff (hd : DiscriminantStatement) :
    D.admissibleΓ (gammaIndex h hr S hj harch D) ↔ essentialPlaces ℚ ⊆ S := by
  rw [gammaIndex, (gammaOrbit ℚ h hr S hj harch).admissibleΓ_iff D]
  exact ((hd (component ℚ).reductive).2.2 S).1

theorem gammaIndex_noncentral {p : (globalGroup ℚ h hr).Points S}
    (hp : p ∈ (D.semisimple (gammaIndex h hr S hj harch D)).val) (v : S) :
    ¬ CentralSection (p.2 v) := by
  rw [gammaIndex, (gammaOrbit ℚ h hr S hj harch).semisimple_orbital D] at hp
  exact gammaOrbit_noncentral ℚ h hr S hj harch hp v

theorem gammaIndex_notMem_Γunip : gammaIndex h hr S hj harch D ∉ D.Γunip := by
  let a := gammaOrbit ℚ h hr S hj harch
  have hp := a.mem_semisimpleClass
  rw [← a.semisimple_orbital D] at hp
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
  intro hu
  exact gammaIndex_noncentral h hr S hj harch D hp ⟨.inl w, harch w⟩
    (centralPoint_of_mem_Γunip hu hp _)

end SL2Pair
end Langlands.Stabilization.Geometric.Descent
