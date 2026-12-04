import Langlands.Analysis.SmoothProperActionCutoff
import Langlands.Representation.Homological.GroupCohomologyDimensionShift

/-! # Acyclicity of smooth sections with orbit cutoffs -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {Γ E F : Type} [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
variable {U : Set E} [MulAction Γ U]

/-- Smooth fields on the open set, represented by their zero extensions. -/
def smoothSections (U : Set E) (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] : Submodule ℂ (E → F) where
  carrier := {f | ContDiffOn ℝ ∞ f U ∧ ∀ x ∉ U, f x = 0}
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun x hx => by simp [hf.2 x hx]⟩

variable (ρ : Representation ℂ Γ (smoothSections U F)) (w : SmoothOrbitCutoff Γ U)

local notation "A" => Rep.of ρ
local notation "B" => Rep.trivial (k := ℂ) (G := (⊥ : Subgroup Γ)) (smoothSections U F)
local notation "C" => Rep.coind (Subgroup.subtype (⊥ : Subgroup Γ)) B

variable (hU : IsOpen U)

private theorem weight_finite (x : E) : HasFiniteSupport (fun g => w.weight g x) := by
  by_cases hx : x ∈ U
  · obtain ⟨s, hs⟩ := w.locallyFiniteSupport x hx
    exact s.finite_toSet.subset hs.self_of_nhds
  · exact (finite_empty : (∅ : Set Γ).Finite).subset fun g hg =>
      (hg (w.zero_outside g x hx)).elim

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
private theorem weighted_finite (x : E) (f : Γ → F) :
    HasFiniteSupport (fun g => w.weight g x • f g) :=
  (weight_finite w x).subset fun g hg hz => hg (by
    change w.weight g x • f g = 0
    rw [show w.weight g x = 0 from hz, zero_smul])

private def average (f : C) : smoothSections U F := by
  refine ⟨fun x => ∑ᶠ g, w.weight g x • (ρ g⁻¹ (f.val g)).val x, ?_, ?_⟩
  · apply contDiffOn_finsum_of_eventually_support_subset hU
    · intro g
      exact (w.smooth g).smul (ρ g⁻¹ (f.val g)).property.1
    · intro x hx
      obtain ⟨s, hs⟩ := w.locallyFiniteSupport x hx
      exact ⟨s, hs.mono fun y hy =>
        (support_smul_subset_left (fun g => w.weight g y) _).trans hy⟩
  · intro x hx
    simp [w.zero_outside _ x hx]

private def orbitEmbedding : A ⟶ C :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ({ toFun := fun v => ⟨fun g => ρ g v, by
         intro g h
         have hg : (g : Γ) = 1 := Subgroup.mem_bot.mp g.property
         change ρ ((g : Γ) * h) v = ρ h v
         rw [hg, one_mul]⟩
       map_add' := fun a b => Subtype.ext (funext fun g => map_add (ρ g) a b)
       map_smul' := fun c a => Subtype.ext (funext fun g => map_smul (ρ g) c a) } :
      smoothSections U F →ₗ[ℂ] Representation.coindV (Subgroup.subtype (⊥ : Subgroup Γ)) (B).ρ)
    (fun g v => Subtype.ext (funext fun h => by
      change ρ h (ρ g v) = ρ (h * g) v
      rw [map_mul]; rfl))

variable (L : Γ → U → F →ₗ[ℂ] F)
  (hρ : ∀ (g : Γ) (a : smoothSections U F) (x : U),
    (ρ g a).val x = L g x (a.val (g⁻¹ • x : U)))

private def averageHom : C ⟶ A := by
  let p : C →ₗ[ℂ] smoothSections U F :=
    { toFun := average ρ w hU
      map_add' := by
        intro a b
        apply Subtype.ext; funext x
        change (∑ᶠ g, w.weight g x • (ρ g⁻¹ (a.val g + b.val g)).val x) =
          (∑ᶠ g, w.weight g x • (ρ g⁻¹ (a.val g)).val x) +
          (∑ᶠ g, w.weight g x • (ρ g⁻¹ (b.val g)).val x)
        simp only [map_add, Submodule.coe_add, Pi.add_apply, smul_add]
        exact finsum_add_distrib (weighted_finite w x _) (weighted_finite w x _)
      map_smul' := by
        intro c a
        apply Subtype.ext; funext x
        change (∑ᶠ g, w.weight g x • (ρ g⁻¹ (c • a.val g)).val x) =
          c • (∑ᶠ g, w.weight g x • (ρ g⁻¹ (a.val g)).val x)
        rw [smul_finsum' c (weighted_finite w x (fun g => (ρ g⁻¹ (a.val g)).val x))]
        apply finsum_congr
        intro g
        rw [map_smul, Submodule.coe_smul, Pi.smul_apply]
        exact smul_comm _ _ _ }
  refine Rep.ofHom (p.intertwiningMap_of_isIntertwiningMap _ _ fun h f => ?_)
  apply Subtype.ext; funext x
  by_cases hx : x ∈ U
  · let z : U := ⟨x, hx⟩
    change (∑ᶠ g, w.weight g x • (ρ g⁻¹ (f.val (g * h))).val x) = (ρ h (p f)).val (z : E)
    rw [hρ h (p f) z]
    change _ = L h z (∑ᶠ g, w.weight g (h⁻¹ • z : U) • (ρ g⁻¹ (f.val g)).val (h⁻¹ • z : U))
    rw [map_finsum (L h z) (weighted_finite w _ _)]
    refine Eq.trans ?_ (finsum_comp_equiv (Equiv.mulRight h))
    apply finsum_congr
    intro g
    change w.weight g x • (ρ g⁻¹ (f.val (g * h))).val x =
      L h z (w.weight (g * h) (h⁻¹ • z : U) •
        (ρ (g * h)⁻¹ (f.val (g * h))).val (h⁻¹ • z : U))
    rw [LinearMap.map_smul_of_tower, w.equivariant g h, smul_inv_smul, ← hρ h _ z,
      ← Module.End.mul_apply, ← map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  · exact (p ((C).ρ h f)).property.2 x hx |>.trans ((ρ h (p f)).property.2 x hx).symm

include w hU hρ in
/-- A representation on smooth fields acting by transport along the base action and a
linear map of fibers is acyclic in positive degrees when the action has cutoff weights. -/
theorem groupCohomology_isZero_succ_smoothSections (n : ℕ) :
    IsZero (groupCohomology A (n + 1)) := by
  apply groupCohomology_isZero_succ_of_coinduced_retract B (orbitEmbedding ρ)
    (averageHom ρ w hU L hρ) _ n
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext; funext x
  by_cases hx : x ∈ U
  · change (∑ᶠ g, w.weight g x • (ρ g⁻¹ (ρ g a)).val x) = a.val x
    simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [← finsum_smul' (weight_finite w x), w.sum_eq_one x hx, one_smul]
  · exact (average ρ w hU ((orbitEmbedding ρ).hom a)).property.2 x hx |>.trans
      (a.property.2 x hx).symm

end Langlands.Analysis
