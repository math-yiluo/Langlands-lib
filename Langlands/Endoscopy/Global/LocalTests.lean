import Langlands.Stabilization.Geometric.CentralCharacter
import Langlands.GroupScheme.AffinePointSmoothFunctions
import Langlands.GroupScheme.IntegralModel.ReductiveModelFibre
import Langlands.Global.FiniteCompletionIntegers

/-! # Equivariant local tests on ordinary components -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F] {v : Place F}

/-- The local components, central homomorphisms and character, and compact subgroups.
The index set also admits a one-component auxiliary group. -/
structure LocalTestData (v : Place F) where
  I : Type
  inhabited : Nonempty I
  finite : Finite I
  C : I → Component (AtPlace F v)
  Z : Type
  [group : Group Z]
  embed : ∀ i, Z →* (C i).points
  central : ∀ i z (x : (C i).points), Commute (embed i z) x
  χ : Z →* ℂˣ
  K : ∀ i, Subgroup (C i).points
  compact : ∀ i, letI := (C i).pointTopology
                 IsCompact (K i : Set (C i).points)
  maximal : ∀ (_ : ∃ w, v = .inl w) i, letI := (C i).pointTopology
    ∀ L : Subgroup (C i).points, IsCompact (L : Set (C i).points) → K i ≤ L → L = K i

attribute [instance] LocalTestData.group

namespace LocalTestData

/-- The source at a single place, with the local restriction of the automorphic character. -/
def source {G : GlobalKGroup F} {Z : GlobalCentralTorus G} (ζ : Z.Character) (v : Place F)
    (K : ∀ i, Subgroup ((G.localGroup v).component i).points)
    (hc : ∀ i, letI := ((G.localGroup v).component i).pointTopology
               IsCompact (K i : Set ((G.localGroup v).component i).points))
    (hm : ∀ (_ : ∃ w, v = .inl w) i, letI := ((G.localGroup v).component i).pointTopology
      ∀ L : Subgroup ((G.localGroup v).component i).points,
        IsCompact (L : Set ((G.localGroup v).component i).points) → K i ≤ L → L = K i) :
    LocalTestData v where
  I := (G.localGroup v).Index
  inhabited := (G.localGroup v).nonempty
  finite := (G.localGroup v).finite
  C := (G.localGroup v).component
  Z := Z.LocalPoints v
  embed i := rationalPoints.map ((Z.localTorus v).embed i)
  central i z x := commute_of_mem_center ((Z.localTorus v).central i _ z) x
  χ := ζ.localCharacter v
  K := K
  compact := hc
  maximal := hm

/-- Both translation variables range through the fixed compact subgroup. -/
def biFinite {H : Type} [Group H] (K : Subgroup H) : Submodule ℂ (H → ℂ) where
  carrier := {f | ∃ W : Submodule ℂ (H → ℂ), FiniteDimensional ℂ W ∧
    ∀ a b : K, (fun x => f (a.val * x * b.val)) ∈ W}
  zero_mem' := ⟨⊥, inferInstance, fun _ _ => Submodule.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨U, hU, hu⟩ ⟨W, hW, hw⟩
    exact ⟨U ⊔ W, inferInstance, fun a b => Submodule.add_mem_sup (hu a b) (hw a b)⟩
  smul_mem' := by
    rintro c f ⟨U, hU, hu⟩
    exact ⟨U, hU, fun a b => U.smul_mem c (hu a b)⟩

/-- Local constancy at finite places, and real plot smoothness with two-sided
compact finiteness at infinity. -/
def smooth : (v : Place F) → (C : Component (AtPlace F v)) →
    Subgroup C.points → Submodule ℂ (C.points → ℂ)
  | .inl w, C, K =>
    let A := CommAlgCat.of (AtPlace F (.inl w)) (AtPlace F (.inl w))
    let e := GaloisPointComparison.rationalCoeffEquiv (AtPlace F (.inl w)) C.G
    let pull : (C.points → ℂ) →ₗ[ℂ] (C.G.affinePoints A → ℂ) :=
      { toFun := fun f x => f (e.symm x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (C.G.plotSmoothFunctions A (NumberField.InfinitePlace.Completion.extensionEmbedding w)).comap pull ⊓
      biFinite K
  | .inr _, C, _ =>
    letI := C.pointTopology
    { carrier := {f | IsLocallyConstant f}
      zero_mem' := IsLocallyConstant.const 0
      add_mem' := fun hf hg => IsLocallyConstant.comp₂ hf hg (· + ·)
      smul_mem' := fun c _ hf => IsLocallyConstant.comp hf (c • ·) }

variable (A : LocalTestData v)

/-- Equivariant tests on one component, with compact support modulo the central group. -/
def componentTests (i : A.I) : Submodule ℂ ((A.C i).points → ℂ) :=
  letI := (A.C i).pointTopology
  { carrier := {f | f ∈ smooth v (A.C i) (A.K i) ∧
      (∀ z x, f (A.embed i z * x) = ((A.χ z)⁻¹ : ℂˣ).val * f x) ∧
      ∃ L : Set (A.C i).points, IsCompact L ∧
        ∀ x, f x ≠ 0 → ∃ z, A.embed i z * x ∈ L}
    zero_mem' := ⟨Submodule.zero_mem _, by simp, ∅, isCompact_empty, by simp⟩
    add_mem' := by
      rintro f g ⟨hf, cf, L, hL, sf⟩ ⟨hg, cg, U, hU, sg⟩
      refine ⟨Submodule.add_mem _ hf hg, ?_, L ∪ U, hL.union hU, ?_⟩
      · intro z x
        simp only [Pi.add_apply, cf, cg, mul_add]
      · intro x hx
        by_cases h : f x = 0
        · obtain ⟨z, hz⟩ := sg x (by simpa [h] using hx)
          exact ⟨z, Or.inr hz⟩
        · obtain ⟨z, hz⟩ := sf x h
          exact ⟨z, Or.inl hz⟩
    smul_mem' := by
      rintro c f ⟨hf, cf, L, hL, sf⟩
      refine ⟨Submodule.smul_mem _ c hf, ?_, L, hL, ?_⟩
      · intro z x
        simp only [Pi.smul_apply, cf, smul_eq_mul, mul_left_comm c]
      · exact fun x hx => sf x fun h => hx (by simp [h]) }

/-- Functions on the disjoint union, written as a finite family. -/
abbrev Test := ∀ i, A.componentTests i

/-- Evaluation on a specified local component. -/
def eval (i : A.I) (x : (A.C i).points) : A.Test →ₗ[ℂ] ℂ where
  toFun f := (f i).val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_central (f : A.Test) (i : A.I) (z : A.Z) (x : (A.C i).points) :
    A.eval i (A.embed i z * x) f = ((A.χ z)⁻¹ : ℂˣ).val * A.eval i x f :=
  (f i).property.2.1 z x

/-- Arthur's unit on each component has value one on the level and vanishes off `ZK`. -/
def IsUnitTest (f : A.Test) : Prop :=
  ∀ i, (∀ k ∈ A.K i, A.eval i k f = 1) ∧
    ∀ x, A.eval i x f ≠ 0 → ∃ z, A.embed i z * x ∈ A.K i

theorem unit_value {f : A.Test} (hf : A.IsUnitTest f) (i : A.I) (z : A.Z)
    {k : (A.C i).points} (hk : k ∈ A.K i) :
    A.eval i (k * A.embed i z) f = ((A.χ z)⁻¹ : ℂˣ).val := by
  rw [← (A.central i z k).eq, eval_central, (hf i).1 k hk, mul_one]

theorem unit_unique {f g : A.Test} (hf : A.IsUnitTest f) (hg : A.IsUnitTest g) : f = g := by
  funext i
  apply Subtype.ext
  funext x
  change A.eval i x f = A.eval i x g
  by_cases h : ∃ z, A.embed i z * x ∈ A.K i
  · obtain ⟨z, hz⟩ := h
    have he := ((hf i).1 _ hz).trans ((hg i).1 _ hz).symm
    rw [eval_central, eval_central] at he
    exact mul_left_cancel₀ (Units.ne_zero _) he
  · exact (not_ne_iff.mp (mt ((hf i).2 x) h)).trans (not_ne_iff.mp (mt ((hg i).2 x) h)).symm

/-- At a good finite place each level comes from a reductive integral model. -/
def Hyperspecial {p : FinitePlace F} (B : LocalTestData (Sum.inr p : Place F)) : Prop :=
  letI := FiniteCompletion.valuativeRel p
  ∀ i, ∃ M : IntegralModel 𝒪[FiniteCompletion F p] (FiniteCompletion F p) (B.C i).G,
    IsReductive M.group ∧ M.integralPoints = B.K i

/-- The character is trivial where the central group meets the level. -/
def Unramified : Prop :=
  ∀ i z, A.embed i z ∈ A.K i → A.χ z = 1

theorem unramified_of_unit {f : A.Test} (hf : A.IsUnitTest f) : A.Unramified := by
  intro i z hz
  have h := A.unit_value hf i z (A.K i).one_mem
  rw [one_mul, (hf i).1 _ hz] at h
  exact inv_eq_one.mp (Units.ext h.symm)

section Unit

open scoped Classical

private def unitFn (i : A.I) (x : (A.C i).points) : ℂ :=
  if h : ∃ z, A.embed i z * x ∈ A.K i then (A.χ h.choose).val else 0

private theorem unitFn_spec (h : A.Unramified) (i : A.I) {x : (A.C i).points}
    {z : A.Z} (hz : A.embed i z * x ∈ A.K i) : A.unitFn i x = (A.χ z).val := by
  have hx : ∃ z, A.embed i z * x ∈ A.K i := ⟨z, hz⟩
  rw [unitFn, dite_eq_left hx]
  have he := h i (hx.choose * z⁻¹) (by
    simpa only [map_mul, map_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
      using (A.K i).mul_mem hx.choose_spec ((A.K i).inv_mem hz))
  rw [map_mul, map_inv, mul_inv_eq_one] at he
  rw [he]

private theorem unitFn_zero (i : A.I) {x : (A.C i).points}
    (hx : ¬∃ z, A.embed i z * x ∈ A.K i) : A.unitFn i x = 0 := dite_eq_right hx

private theorem unitFn_right (h : A.Unramified) (i : A.I) (x : (A.C i).points)
    {k : (A.C i).points} (hk : k ∈ A.K i) : A.unitFn i (x * k) = A.unitFn i x := by
  by_cases hx : ∃ z, A.embed i z * x ∈ A.K i
  · obtain ⟨z, hz⟩ := hx
    rw [A.unitFn_spec h i hz]
    exact A.unitFn_spec h i (by rw [← mul_assoc]; exact (A.K i).mul_mem hz hk)
  · rw [A.unitFn_zero i hx]
    apply A.unitFn_zero i
    rintro ⟨z, hz⟩
    exact hx ⟨z, by simpa only [← mul_assoc, mul_inv_cancel_right]
      using (A.K i).mul_mem hz ((A.K i).inv_mem hk)⟩

private theorem unitFn_central (h : A.Unramified) (i : A.I) (z : A.Z)
    (x : (A.C i).points) :
    A.unitFn i (A.embed i z * x) = ((A.χ z)⁻¹ : ℂˣ).val * A.unitFn i x := by
  by_cases hx : ∃ w, A.embed i w * x ∈ A.K i
  · obtain ⟨w, hw⟩ := hx
    have hz : A.embed i (w * z⁻¹) * (A.embed i z * x) ∈ A.K i := by
      simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using hw
    rw [A.unitFn_spec h i hz, A.unitFn_spec h i hw, map_mul, map_inv, Units.val_mul, mul_comm]
  · rw [A.unitFn_zero i hx, mul_zero]
    apply A.unitFn_zero i
    rintro ⟨w, hw⟩
    exact hx ⟨w * z, by rwa [map_mul, mul_assoc]⟩

variable {p : FinitePlace F} (B : LocalTestData (Sum.inr p : Place F))

/-- The level is open in the evaluation topology and translation is continuous. -/
def OpenLevel : Prop :=
  ∀ i, letI := (B.C i).pointTopology
       IsOpen (B.K i : Set (B.C i).points) ∧ IsTopologicalGroup (B.C i).points

/-- The spherical test determined by the central character and compact open level. -/
def unitTest (h : B.Unramified) (ho : B.OpenLevel) : B.Test := fun i =>
  ⟨B.unitFn i, by
    refine ⟨?_, B.unitFn_central h i, B.K i, B.compact i, ?_⟩
    · let _ := (B.C i).pointTopology
      let _ := (ho i).2
      change IsLocallyConstant (B.unitFn i)
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have hc : Continuous (fun y => x⁻¹ * y) := continuous_const.mul continuous_id
      have hm : x⁻¹ * x ∈ B.K i := by rw [inv_mul_cancel]; exact (B.K i).one_mem
      filter_upwards [(ho i).1.preimage hc |>.mem_nhds (x := x) hm] with y hy
      simpa only [mul_inv_cancel_left] using B.unitFn_right h i x (k := x⁻¹ * y) hy
    · intro x hx
      exact by_contra fun he => hx (B.unitFn_zero i he)⟩

theorem isUnitTest_unitTest (h : B.Unramified) (ho : B.OpenLevel) :
    B.IsUnitTest (B.unitTest h ho) := by
  intro i
  constructor
  · intro k hk
    change B.unitFn i k = 1
    have h1 : B.embed i 1 * k ∈ B.K i := by simpa using hk
    rw [B.unitFn_spec h i h1, map_one, Units.val_one]
  · intro x hx
    exact by_contra fun he => hx (B.unitFn_zero i he)

end Unit

end LocalTestData
end Langlands.Endoscopy.Global
