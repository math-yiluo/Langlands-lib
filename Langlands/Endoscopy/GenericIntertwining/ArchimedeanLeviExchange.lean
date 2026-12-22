import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviSections

/-! Induction from one of two exchanged summands on both open charts. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.Realized
open Langlands.RealReductive
open scoped _root_.InnerProductSpace

universe u v w d
variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {c : Component H G}
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}
  (r : c.Realized S R) (P : ParabolicPair S)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
  (π : HilbertRepresentation.{w,d} (r.fullLevi P hp))
local notation "C" => leviCharts r P hp
local notation "D" => HilbertRepresentation.action π (Component.ε (leviCharts r P hp))
local notation "B" => onSubgroup (leviCharts r P hp) π
variable {V : Submodule ℂ π.Space} (hV : (r.leviCharts P hp).Constituent π V)
  (hex : V.map (π.action (r.leviCharts P hp).ε).toLinearMap = Vᗮ)
local notation "U" => part (leviCharts r P hp) π hV

/-- Projection to the selected constituent. -/
def project : π.Space →L[ℂ] (U).Space := by
  let : CompleteSpace V := hV.1.completeSpace_coe
  exact V.orthogonalProjectionOnto

local notation "p" => project r P hp π hV

theorem project_self (x : V) : (p) (V.subtype x) = x := by
  let : CompleteSpace V := hV.1.completeSpace_coe
  exact V.orthogonalProjectionOnto_mem_subspace_eq_self x

include hex in
theorem project_other (x : V) : (p) ((D) (V.subtype x)) = 0 := by
  let : CompleteSpace V := hV.1.completeSpace_coe
  have hx : (D) x ∈ Vᗮ := by rw [← hex]; exact ⟨x,x.property,rfl⟩
  exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hx

include hex in
theorem sum_pair (x : π.Space) : V.subtype ((p) x) + (D) (V.subtype ((p) ((D) x))) = x := by
  let : CompleteSpace V := hV.1.completeSpace_coe
  have hx : x - V.subtype ((p) x) ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal x
  rw [← hex] at hx
  obtain ⟨y,hy,he⟩ := hx
  let z : V := ⟨y,hy⟩
  have hz : (D) (V.subtype z) = x - V.subtype ((p) x) := he
  have hz' : (p) ((D) x) = z := by
    have h := congrArg (fun t => (p) ((D) t)) hz
    simp only [r.reflect_involutive P hp π (V.subtype z), map_sub, r.project_self P hp π hV] at h
    erw [r.project_other P hp π hV hex ((p) x), sub_zero] at h
    exact h.symm
  rw [hz', hz, add_comm, sub_add_cancel]

include hex in
theorem project_action (m : P.leviSubgroup) (x : π.Space) :
    (p) ((B).action m x) = (U).action m ((p) x) := by
  have h (y z : V) : (p) ((B).action m (y.val + (D) z)) = (U).action m y := by
    rw [map_add, ← r.reflect_action P hp π, map_add]
    change (p) (V.subtype ((U).action m y)) +
      (p) ((D) (V.subtype ((U).action ((C).τ m) z))) = _
    erw [r.project_self P hp π hV, r.project_other P hp π hV hex, add_zero]
  have he := h ((p) x) ((p) ((D) x))
  change (p) ((B).action m (V.subtype ((p) x) + (D) (V.subtype ((p) ((D) x))))) = _ at he
  rwa [r.sum_pair P hp π hV hex] at he

variable (ν : P.ComplexDual) (hν : (r.selfOuter P hp).parameter ν = ν)
  {ξ : P.ComplexDual} (hξ : SplitAction ((r.leviCharts P hp).part π hV) ξ)

include hξ hex in
theorem project_mem (F : r.fullSections P hp π ν) :
    (p) ∘ F.val ∈ c.induced P (onZero (U)) (ν + ξ) none := by
  refine ⟨fun b => ?_, by intro _ _ ha; cases ha⟩
  rw [← hξ.sections_eq ν]
  exact leviSections_map ν (σ := (B)) (σ' := (U)) (p) (r.project_action P hp π hV hex)
    (F.property.1 b)

include hξ hν in
theorem assemble_mem (f : c.induced P (onZero (U)) (ν + ξ) none) :
    (fun g => V.subtype (f.val g) + (D) (V.subtype (f.val (g * c.ε)))) ∈
      r.fullSections P hp π ν := by
  have h (b : Bool) : (fun x => V.subtype (f.val (c.chart b x))) ∈ leviSections (B) ν := by
    have hf := f.property.1 b
    rw [← hξ.sections_eq ν] at hf
    exact leviSections_map ν (σ := (U)) (σ' := (B)) V.subtypeL (fun _ _ => rfl) hf
  constructor
  · intro b
    have ht := (r.leviReflection P hp π ν hν).preserves ⟨_,h (!b)⟩
    simp only [Function.comp_def, c.chart_ε]
    exact (leviSections (B) ν).add_mem (h b) ht
  · intro g A ha
    cases ha
    dsimp only
    rw [mul_assoc, c.square, mul_one, map_add, r.reflect_involutive P hp π, add_comm]

/-- Evaluation of the orthogonal projection on *both* charts. The reflected
translate of the projected function recovers the complementary coordinate. -/
def exchange (hex : V.map (D).toLinearMap = Vᗮ) (hν : (r.selfOuter P hp).parameter ν = ν)
    (hξ : SplitAction (U) ξ) : r.fullSections P hp π ν ≃ₗ[ℂ]
      c.induced P (onZero (U)) (ν + ξ) none where
  toFun F := ⟨_, r.project_mem P hp π hV hex ν hξ F⟩
  invFun f := ⟨_, r.assemble_mem P hp π hV ν hν hξ f⟩
  left_inv F := by
    apply Subtype.ext
    funext g
    change V.subtype ((p) (F.val g)) + (D) (V.subtype ((p) (F.val (g * c.ε)))) = F.val g
    rw [F.property.2 g (D) rfl, r.sum_pair P hp π hV hex]
  right_inv f := by
    apply Subtype.ext
    funext g
    change (p) (V.subtype (f.val g) + (D) (V.subtype (f.val (g * c.ε)))) = f.val g
    erw [map_add, r.project_self P hp π hV,
      r.project_other P hp π hV hex, add_zero]
  map_add' F F' := Subtype.ext (funext fun g => map_add (p) (F.val g) (F'.val g))
  map_smul' a F := Subtype.ext (funext fun g => map_smul (p) a (F.val g))

include hν hξ hex in
theorem exchange_action (x : G) (F : r.fullSections P hp π ν) :
    r.exchange P hp π hV ν hex hν hξ (r.fullAction P hp π ν x F) =
      c.induction P (onZero (U)) (ν + ξ) none x (r.exchange P hp π hV ν hex hν hξ F) := rfl

include hν hξ hex in
theorem exchange_inverse (f : c.induced P (onZero (U)) (ν + ξ) none) (g : G) :
    ((r.exchange P hp π hV ν hex hν hξ).symm f).val g =
      V.subtype (f.val g) + (D) (V.subtype (f.val (g * c.ε))) := rfl

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.Realized
