import Langlands.Endoscopy.Weighted.DiagramActions
import Langlands.Endoscopy.DualWeylStabilizer
import Langlands.LinearAlgebra.RootDatumEllipticDescent
import Mathlib.Basic.Complex.Basic

/-! # Restriction of the twisted dual point to the simply connected centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Multiplicative Langlands.LinearAlgebra.RootDatumEllipticDescent

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)

/-- Restriction along the simply connected torus, before taking Galois invariants. -/
def DiagramTorusMaps.dualPoint (T : DiagramTorusMaps D D' E A B) (s : D.Y →+ Additive ℂˣ) :
    Multiplicative E.Y →* ℂˣ := (s.comp T.f).toMultiplicative

namespace DiagramAmbient
variable (s : D.Y →+ Additive ℂˣ)

theorem dualPoint_apply (y : E.Y) :
    T.dualPoint s (ofAdd y) = (s (C.g (C.e y))).toMul := by rw [C.lift]; rfl

/-- The image of a folded coroot belongs to the ambient coroot lattice. -/
theorem norm_coroot_mem (θ : D.datum.Aut) (n k : ℕ) (i : D.I) :
    k • diagramNorm (D := D) θ n (D.datum.coroot i) ∈ corootLattice D := by
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  apply Submodule.smul_mem
  unfold diagramNorm
  apply Submodule.sum_mem
  intro l _
  have h (m : ℕ) : D.datum.coroot (θ.indexEquiv^[m] i) =
      (diagramTwist (D := D) θ ^ m) (D.datum.coroot i) := by
    rw [LinearEquiv.pow_apply]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coroot_indexEquiv, ih]
      rfl
  rw [← h]
  exact (D.datum.flip.rootSpanMem ℤ _).property

variable (hfold : ∀ j, C.g (G.datum.coroot j) ∈ corootLattice D)

include C hfold in
theorem image_mem (y : E.Y) : T.f y ∈ corootLattice D := by
  rw [← C.lift]
  have he : C.e y ∈ corootLattice G := C.cover ▸ (show C.e y ∈ LinearMap.range C.e from ⟨y, rfl⟩)
  change C.e y ∈ Submodule.span ℤ (Set.range G.datum.coroot) at he
  generalize C.e y = z at he ⊢
  induction he using Submodule.span_induction with
  | mem x h => obtain ⟨j, rfl⟩ := h; exact hfold j
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

variable {Γ : Type*} [Group Γ] (a : Representation ℤ Γ E.Y)
  (lift : Γ → D.Y → D.Y) (hlift : ∀ σ y, lift σ (T.f y) = T.f (a σ y))
  (α t : Γ → D.Y →+ Additive ℂˣ) (hc : ∀ σ y, y ∈ corootLattice D → α σ y = 0)
  (hs : ∀ σ y, s y = α σ y + (t σ y - t σ (diagramTwist (D := D) T.θ y)) + s (lift σ y))

include C hfold hlift hc hs in
/-- The central term vanishes on the coroot lattice and the torus correction
vanishes on fixed cocharacters. -/
theorem dualPoint_fixed (σ : Γ) (y : E.Y) :
    T.dualPoint s (ofAdd (a σ y)) = T.dualPoint s (ofAdd y) := by
  have he := hs σ (T.f y)
  rw [T.fixed, sub_self, hc _ _ (C.image_mem hfold _), zero_add, zero_add, hlift] at he
  exact congrArg Additive.toMul he.symm

include C hfold hlift hc hs in
theorem dualPoint_weyl (σ : Γ) (w : E.datum.weylGroup)
    (hw : ∀ y, a σ⁻¹ y = w.val.coweightMap y) : FixesDualPoint E (T.dualPoint s) w := by
  intro y
  change T.dualPoint s (ofAdd (w.val.coweightMap y)) = _
  rw [← hw]
  exact C.dualPoint_fixed s hfold a lift hlift α t hc hs _ _

variable (κ : Multiplicative E.Y →* ℂˣ)

/-- Matching on the dual roots which are trivial at the restricted point.
The coroot and the root are compared using the same torus identification. -/
def MatchesRoot (i : E.I) (j : H.I) : Prop :=
  E.datum.coroot i = C.h (H.datum.coroot j) ∧
  ∀ y, E.datum.root' i (C.h y) = H.datum.root' j y

private theorem reflect {i : E.I} {j : H.I} (h : C.MatchesRoot i j) (y : H.Y) :
    (RootPairing.weylGroup.ofIdx E.datum i).val.coweightEquiv (C.h y) =
      C.h ((RootPairing.weylGroup.ofIdx H.datum j).val.coweightEquiv y) := by
  change E.datum.coreflection i (C.h y) = C.h (H.datum.coreflection j y)
  rw [RootPairing.coreflection_apply, RootPairing.coreflection_apply, h.1, h.2,
    map_sub, map_zsmul]

/-- Every product of reflections in the neutral dual roots is transported
from the barred endoscopic Weyl group. -/
theorem dualRootWeyl_transport
    (hm : ∀ i, κ (ofAdd (E.datum.coroot i)) = 1 → ∃ j, C.MatchesRoot i j)
    (w : E.datum.weylGroup) (hw : w ∈ dualRootWeyl E κ) :
    ∃ u : H.datum.weylGroup, ∀ y, w.val.coweightEquiv (C.h y) = C.h (u.val.coweightEquiv y) := by
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    obtain ⟨j, hj⟩ := hm i hi
    exact ⟨RootPairing.weylGroup.ofIdx H.datum j, C.reflect hj⟩
  | one => exact ⟨1, fun _ => rfl⟩
  | mul v w _ _ hv hw =>
    obtain ⟨t, ht⟩ := hv
    obtain ⟨u, hu⟩ := hw
    refine ⟨t * u, fun y => ?_⟩
    change w.val.coweightEquiv (v.val.coweightEquiv (C.h y)) =
      C.h (u.val.coweightEquiv (t.val.coweightEquiv y))
    rw [ht, hu]
  | inv w _ hw =>
    obtain ⟨u, hu⟩ := hw
    refine ⟨u⁻¹, fun y => ?_⟩
    change w.val.coweightEquiv.symm (C.h y) = C.h (u.val.coweightEquiv.symm y)
    rw [LinearEquiv.symm_apply_eq, hu, LinearEquiv.apply_symm_apply]

/-- Inertia acting nontrivially on the barred based datum cannot lie
in the reflection subgroup cut out by the dual point. -/
theorem notMem_dualRootWeyl
    (hm : ∀ i, κ (ofAdd (E.datum.coroot i)) = 1 → ∃ j, C.MatchesRoot i j)
    (w : E.datum.weylGroup) (v : H.datum.weylGroup) (b : H.datum.Aut)
    (hb : b ∈ basedAutomorphisms H.datum H.base) (hne : b ≠ 1)
    (hw : ∀ y, w.val.coweightEquiv (C.h y) = C.h ((v.val * b).coweightEquiv y)) :
    w ∉ dualRootWeyl E κ := by
  intro h
  obtain ⟨u, hu⟩ := C.dualRootWeyl_transport κ hm w h
  have he : v.val * b = u.val := by
    apply RootPairing.Equiv.coweightHom_injective H.datum
    apply MulOpposite.unop_injective
    exact LinearEquiv.ext fun y => C.h.injective ((hw y).symm.trans (hu y))
  have hmem : b ∈ H.datum.weylGroup := by
    rw [show b = v.val⁻¹ * u.val by rw [← he, inv_mul_cancel_left]]
    exact mul_mem (inv_mem v.property) u.property
  exact hne (congrArg Subtype.val (weyl_eq_one_of_mem_based H.base ⟨b, hmem⟩ hb))

/-- Apply the criterion using the lift of a single diagram action. The
Weyl coordinate uses the inverse inertia element on cocharacters. -/
theorem inertia_obstruction
    (hm : ∀ i, κ (ofAdd (E.datum.coroot i)) = 1 → ∃ j, C.MatchesRoot i j)
    {a₁ : A.datum.Aut} {a₂ : B.datum.Aut} {d : D'.datum.Aut} {b : H.datum.Aut}
    {g : G.datum.Aut} (tr : DiagramTransport C a₁ a₂ d b g)
    (hb : b ∈ basedAutomorphisms H.datum H.base) (hne : b ≠ 1)
    (σ : Γ) (ht : ∀ y, tr.lift (T.f y) = T.f (a σ y))
    (w : E.datum.weylGroup) (hw : ∀ y, a σ⁻¹ y = w.val.coweightMap y) :
    w ∉ dualRootWeyl E κ := by
  apply C.notMem_dualRootWeyl κ hm w tr.wH b hb hne
  intro y
  change w.val.coweightMap (C.h y) = _
  have he := tr.endoscopic ((tr.wH.val * b).coweightEquiv y)
  rw [LinearEquiv.symm_apply_apply, ht] at he
  rw [← hw, ← T.inj_f he, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

end DiagramAmbient
end Langlands.Endoscopy.Weighted
