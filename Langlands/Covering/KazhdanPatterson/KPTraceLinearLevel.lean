import Langlands.Covering.KazhdanPatterson.KPTraceLinearTensorSlices
import Langlands.Covering.KazhdanPatterson.KPTraceSmoothTensor
import Langlands.Global.AdelicGroupProduct

/-! # Two-sided finite level of a linear restricted tensor -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Langlands.KazhdanPatterson
open Filter _root_.Topology Set Global kpTraceCentreCoordinates
open scoped Classical RestrictedProduct

section
variable {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] {b : Y → ℂ}

private theorem local_two_sided_level (hl : IsLocallyConstant b) (hk : HasCompactSupport b) :
    ∃ N : Set Y, IsOpen N ∧ (1 : Y) ∈ N ∧ ∀ g, ∀ k ∈ N, b (g * k) = b g ∧ b (k * g) = b g := by
  obtain ⟨V,ho,h1,hv⟩ := kpTrace_local_right_level hl hk
  obtain ⟨W,hp,h2,hw⟩ := kpTrace_local_right_level (hl.comp_continuous continuous_inv)
    (hk.comp_homeomorph (Homeomorph.inv Y))
  refine ⟨V ∩ Inv.inv ⁻¹' W,ho.inter (hp.preimage continuous_inv),⟨h1,by simpa using h2⟩,
    fun g k h => ⟨hv g k h.1,?_⟩⟩
  simpa using hw g⁻¹ k⁻¹ h.2
end

section
variable {ι : Type*} {Y : ι → Type*} [∀ i, Group (Y i)] [∀ i, TopologicalSpace (Y i)]
  [∀ i, IsTopologicalGroup (Y i)] {J : ∀ i, Subgroup (Y i)}
  {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  (p : B →* Πʳ i, [Y i, J i]) (u : ∀ i, Y i → ℂ)

/-- The subgroup preserving every local factor under both left and right multiplication. -/
def kpTraceTensorTwoSidedLevel : Subgroup B where
  carrier := {k | ∀ i g, u i (g * p k i) = u i g ∧ u i (p k i * g) = u i g}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy i g
    rw [map_mul,RestrictedProduct.mul_apply, ← mul_assoc, (hy i _).1, (hx i _).1,
      mul_assoc, (hx i _).2, (hy i _).2]
    exact ⟨rfl,rfl⟩
  inv_mem' := by
    intro x hx i g
    rw [map_inv,RestrictedProduct.inv_apply]
    exact ⟨by simpa using (hx i (g * (p x i)⁻¹)).1.symm,
      by simpa using (hx i ((p x i)⁻¹ * g)).2.symm⟩

theorem kpTraceTensorTwoSidedLevel.isOpen (hp : Continuous p)
    (hk : ∀ i, HasCompactSupport (u i))
    (hl : ∀ i, IsLocallyConstant (u i) ∨ ∀ k, p k i = 1)
    (hu : ∀ᶠ i in cofinite, ∀ g, u i g = if g ∈ J i then 1 else 0) :
    IsOpen (kpTraceTensorTwoSidedLevel p u : Set B) := by
  let P (i : ι) := ∀ g, u i g = if g ∈ J i then 1 else 0
  have hex (i : ι) : ∃ N : Set (Y i), IsOpen N ∧ (1 : Y i) ∈ N ∧ (P i → (J i : Set (Y i)) ⊆ N) ∧
      ∀ k, p k i ∈ N → ∀ g, u i (g * p k i) = u i g ∧ u i (p k i * g) = u i g := by
    rcases hl i with h|h
    · by_cases hP : P i
      · have ho : IsOpen (J i : Set (Y i)) := by
          have he : (J i : Set (Y i)) = u i ⁻¹' {1} := by ext g; simp [hP g]
          rw [he]
          exact h _
        refine ⟨_,ho,(J i).one_mem,fun _ => Subset.rfl, fun k hki g => ?_⟩
        rw [hP _, hP _, hP _, (J i).mul_mem_cancel_right hki, (J i).mul_mem_cancel_left hki]
        exact ⟨rfl,rfl⟩
      obtain ⟨N,ho,h1,hv⟩ := local_two_sided_level h (hk i)
      exact ⟨N,ho,h1,fun h => (hP h).elim,fun k hm g => hv g _ hm⟩
    exact ⟨univ,isOpen_univ,mem_univ _,fun _ => subset_univ _,fun k _ g => by simp [h k]⟩
  choose N ho h1 hsub hinv using hex
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hop := RestrictedProduct.isOpen_coordinateBox (A := fun i => (J i : Set (Y i))) N ho (hu.mono hsub)
  have hm : p 1 ∈ RestrictedProduct.coordinateBox (A := fun i => (J i : Set (Y i))) N := by
    rw [map_one]
    exact h1
  filter_upwards [(hop.preimage hp).mem_nhds (show (1 : B) ∈ _ from hm)] with k hki
  exact fun i => hinv i k (hki i)
end
open _root_.MeasureTheory Global Automorphic CompletionPadic NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints
open scoped NNReal Classical
open scoped _root_.CategoryTheory.MonObj
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "e" => adelicHomeomorph K (r+1)
variable (n : ℕ) [NeZero n] (v : Global.FinitePlace K)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "F₀" => FiniteAdelicGroupPoints K GLG
local notation "A₀" => AdelicGroupPoints K GLG

theorem kpTrace_linearTensor_level {u : ∀ w, (L) w → ℂ}
    (hk : ∀ w, HasCompactSupport (u w))
    (hl : ∀ w : Global.FinitePlace K, IsLocallyConstant (u (.inl w)))
    (hu : ∀ᶠ w in cofinite, ∀ g, u w g = if g ∈ (J) w then 1 else 0) :
    let f := linearTensor Q u ∘ (e)
    ∃ M : Subgroup F₀, IsOpen (M : Set F₀) ∧ ∀ k ∈ M, ∀ g : A₀,
      f (g * ofFinite K GLG k) = f g ∧ f (ofFinite K GLG k * g) = f g := by
  intro f
  let p := (Q).symm.toMonoidHom.comp ((e).toMonoidHom.comp (ofFinite K GLG).toMonoidHom)
  have hp : Continuous p := (Q).symm.continuous.comp ((e).continuous.comp (ofFinite K GLG).continuous)
  have hv (w) : IsLocallyConstant (u w) ∨ ∀ k, p k w = 1 := by
    cases w with
    | inl v => exact Or.inl (hl v)
    | inr w =>
      right
      intro k
      change (Q).symm ((e) (ofFinite K GLG k)) (.inr w) = 1
      rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply,adelicHomeomorph_ofFinite,
        ← map_one (kpAdelicGLEval (r+1) (.inr w))]
      apply Units.ext
      ext i j
      change AdelicGL.infinite K (r+1) (AdelicGL.ofFinite K (r+1) (finiteHomeomorph K (r+1) k)) i j w =
        AdelicGL.infinite K (r+1) 1 i j w
      rw [AdelicGL.infinite_ofFinite,map_one]
  refine ⟨kpTraceTensorTwoSidedLevel p u,kpTraceTensorTwoSidedLevel.isOpen p u hp hk hv hu,
    fun k h g => ?_⟩
  change ∀ w x, u w (x * p k w) = u w x ∧ u w (p k w * x) = u w x at h
  simp only [f, Function.comp_apply, linearTensor, map_mul, RestrictedProduct.mul_apply]
  exact ⟨finprod_congr fun w => (h w _).1, finprod_congr fun w => (h w _).2⟩

end Langlands.KazhdanPatterson
