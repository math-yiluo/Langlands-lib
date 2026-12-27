import Langlands.Stabilization.Geometric.LeviLocalClasses
import Langlands.Stabilization.Geometric.CompactOrbitalCut

/-! # Ordinary finite factors and finite height support modulo central translations -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula.Ordinary
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open scoped Classical CategoryTheory.MonObj Pointwise

universe u w

namespace Langlands.Stabilization.Geometric

section

variable {X Y : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [LocallyCompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [AddCommGroup Y]
  {D : HeightChart X Y} {Z : Subgroup X} {χ : Z →* Circle} {J : Type*}
  (O : OrbitalChart D J)

theorem central_orbital_saturatedCut (f : centralAc D Z χ) (S : Set Y) (j : J) :
    (centralTests O Z χ).orbital j (saturatedCut D Z χ S f) =
      (centralSaturation D Z id S).indicator (1 : Y → ℂ) (O.ht j) *
        (centralTests O Z χ).orbital j f :=
  almost_orbital_acCut O _ f.val j

theorem finite_heights_of_compactPart {f : centralAc D Z χ} (hf : f ∈ compactPart D Z χ) :
    ∃ S : Set Y, S.Finite ∧ ∀ j, O.ht j ∉ centralSaturation D Z id S →
      (centralTests O Z χ).orbital j f = 0 := by
  obtain ⟨C, hc, hs⟩ := (mem_centralCompact.mp hf).2
  let S := D.height '' C
  have he : saturatedCut D Z χ S f = f := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    rw [saturatedCut_apply]
    by_cases h : f.val.val x = 0
    · rw [h, mul_zero]
    have hx : D.height x ∈ centralSaturation D Z id S := by
      obtain ⟨z, hz, y, hy, rfl⟩ := Set.mem_mul.mp (hs (subset_closure h))
      rw [height_mul_left, add_mem_centralSaturation_iff D Z id S ⟨z, hz⟩]
      exact ⟨1, by simpa using (show D.height y ∈ S from ⟨y, hy, rfl⟩)⟩
    rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
  refine ⟨S, finite_height_image D hc, fun j hj => ?_⟩
  have h := central_orbital_saturatedCut O f S j
  rwa [he, Set.indicator_of_notMem hj, zero_mul] at h

end

namespace LocalLeviTests

open GeometricTests
attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} (hζ : ζ.IsUnitary) (v : FinitePlace F)

private local instance : ValuativeRel (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).localField
private local instance : IsTopologicalRing (AtPlace F (.inr v)) :=
  inferInstanceAs (IsTopologicalRing (FiniteCompletion F v))
private local instance : T2Space (AtPlace F (.inr v)) :=
  Langlands.BruhatTits.localField_t2Space (AtPlace F (.inr v))

attribute [local instance] RationalTest.component_group RationalTest.component_hausdorff
  RationalTest.component_locallyCompact RationalTest.component_disconnected

variable {I : (M.localGroup (.inr v)).Index → Type w}
  (O : ∀ j, OrbitalChart (((M.localGroup (.inr v)).component j).padicChart) (I j))
  (frame : HaarFrame.{u})

def compactSpace : Submodule ℂ (tests v hζ O frame).Test :=
  ⨅ j, (compactPart ((M.localGroup (.inr v)).component j).padicChart
    (centralImage W (.inr v) j) (imageCharacter hζ (.inr v) j)).comap (LinearMap.proj j)

def ordinary : Submodule ℂ ((M.localGroup (.inr v)).toMultipleGroup.points → ℂ) :=
  (compactSpace hζ v O frame).map (embed v hζ O frame)

/-- Finitely many heights modulo the embedded torus suffice in each component. -/
def FiniteHeights (x : (tests v hζ O frame).Q) : Prop :=
  ∀ j, ∃ S, Set.Finite S ∧ ∀ k : I j, (O j).ht k ∉
    centralSaturation ((M.localGroup (.inr v)).component j).padicChart
      (centralImage W (.inr v) j) id S → (tests v hζ O frame).eval ⟨j, k⟩ x = 0

theorem finiteHeights_iff (x : (tests v hζ O frame).Q) :
    FiniteHeights hζ v O frame x ↔
      ∃ f : (tests v hζ O frame).Test, embed v hζ O frame f ∈ ordinary hζ v O frame ∧
        (tests v hζ O frame).classOf f = x := by
  constructor
  · obtain ⟨a, rfl⟩ : ∃ a, (tests v hζ O frame).classOf a = x := Submodule.mkQ_surjective _ x
    intro h
    choose S hs he using h
    let f : (tests v hζ O frame).Test := fun j =>
      saturatedCut _ _ _ (S j) (a j)
    have hf : f ∈ compactSpace hζ v O frame :=
      (Submodule.mem_iInf _).mpr fun j => saturatedCut_mem (a j) (hs j)
    refine ⟨f, ⟨f, hf, rfl⟩, ((orbitalQuotient _).1 _ _).mpr ?_⟩
    rintro ⟨j, k⟩
    have eq := central_orbital_saturatedCut (O j) (a j) (S j) k
    refine eq.trans ?_
    by_cases hk : (O j).ht k ∈ centralSaturation
        ((M.localGroup (.inr v)).component j).padicChart (centralImage W (.inr v) j) id (S j)
    · rw [Set.indicator_of_mem hk, Pi.one_apply, one_mul]
      rfl
    rw [Set.indicator_of_notMem hk, zero_mul]
    exact (he j k hk).symm
  · rintro ⟨f, ⟨g, hg, h⟩, rfl⟩ j
    have e := embed_injective hζ v O frame h
    subst g
    have hmem : f j ∈ compactPart ((M.localGroup (.inr v)).component j).padicChart
        (centralImage W (.inr v) j) (imageCharacter hζ (.inr v) j) :=
      (Submodule.mem_iInf _).mp hg j
    exact finite_heights_of_compactPart (O j) (f := f j) hmem

variable {V : Finset (Place F)} (K : ArchCompact W V) (hv : Sum.inr v ∈ V)

theorem hecke (a : (tests v hζ O frame).Test) :
    HeckeFactor ζ K ⟨.inr v, hv⟩ (embed v hζ O frame a) := by
  refine ⟨?_, ?_, fun h => by contradiction⟩
  · intro j x z
    have he := (mem_centralAc.mp (a j).property) (identify W (.inr v) j z) x
    exact he.trans (congrArg (fun c : ℂ => c⁻¹ * (a j).val.val x)
      (imageCharacter_apply hζ (.inr v) j z))
  · intro j x
    obtain ⟨L, hL⟩ := (a j).val.property.1
    exact hL.isLocallyConstant.eventually_eq x

theorem ordinaryFactor (i : M.Index)
    {f : (M.localGroup (.inr v)).toMultipleGroup.points → ℂ} (hf : f ∈ ordinary hζ v O frame) :
    OrdinaryFactor ζ K i ⟨.inr v, hv⟩ (part M v i f) := by
  obtain ⟨a, ha, rfl⟩ := hf
  let j := (M.localization (.inr v)).index i
  exact ⟨(mem_centralCompact.mp ((Submodule.mem_iInf _).mp ha j)).2,
    _, hecke hζ v O frame K hv a, fun _ => rfl⟩

end LocalLeviTests
end Langlands.Stabilization.Geometric
