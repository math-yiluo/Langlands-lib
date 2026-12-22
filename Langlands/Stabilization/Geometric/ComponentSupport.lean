import Langlands.Stabilization.Geometric.HeightComparison
import Langlands.TraceFormula.Ordinary.Examples

/-! # Support of single-place products on components of the Levi -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary
open scoped CategoryTheory.MonObj Pointwise Classical

universe u t

namespace Langlands.Stabilization.Geometric.GlobalKGroup

attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] (R : GlobalKGroup F) (i : R.Index)
  {G : GroupScheme (Spec (CommRingCat.of F))} (j : (R.component i).G ⟶ G)

/-- The group of points used at one coordinate of the component indexed by `i`. -/
abbrev factorPoints (w : Place F) :=
  ((R.localGroup w).component ((R.localization w).index i)).points

/-- Distinguished coordinates in the finite product. -/
def splittingCoordinates (V : Finset (Place F)) : Finset V :=
  V.attach.filter (fun w => w.val ∈ geometricPlaces V j)

section Finite

variable (v : FinitePlace F)
local instance : ValuativeRel (FiniteCompletion F v) := (CompletionPadic.topologicalData v).valuativeRel
local instance : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).localField

local notation "bv" => (algebraBaseMap F (FiniteCompletion F v))
local notation "Gv" => (Functor.obj (GroupScheme.baseChange bv) G)
local notation "jv" => (CategoryTheory.Functor.map (GroupScheme.baseChange bv) j)

/-- Full p-adic height, before projection to the global character dual. -/
def factorHeight (x : R.factorPoints i (.inr v)) : RealCharacterDual (FiniteCompletion F v)
    ((GroupScheme.baseChange bv).obj (R.component i).G) :=
  padicHeight ((GroupScheme.baseChange bv).obj (R.component i).G)
    (rationalPoints.map ((R.localization (.inr v)).component i).iso.inv x)

/-- Two bounds for a representative on the distinguished factor. The second
bound uses central translates still in the support. -/
def FiniteSupportBounds (Z : Subgroup (R.factorPoints i (.inr v)))
    (f : R.factorPoints i (.inr v) → ℂ) : Prop :=
  (∀ y, ∃ C : Set (R.factorPoints i (.inr v)), IsCompact C ∧
    tsupport f ∩ R.factorHeight i v ⁻¹' {y} ⊆ (Z : Set _) * C) ∧
  ∃ B : Set (RealCharacterDual (FiniteCompletion F v) Gv), IsCompact B ∧
    ∀ x ∈ tsupport f, ∃ z : Z, z.val * x ∈ tsupport f ∧
      ambientHeight jv (R.factorHeight i v (z.val * x)) ∈ B

theorem finiteSupportBounds_semisimple (hG : IsSemisimple G)
    {f : R.factorPoints i (.inr v) → ℂ}
    (hf : ∀ y, IsCompact (tsupport f ∩ R.factorHeight i v ⁻¹' {y})) :
    R.FiniteSupportBounds i j v ⊥ f := by
  have hg := isSemisimpleFieldExtension F (FiniteCompletion F v) G hG
  have : Subsingleton (rationalCharacters Gv) := hg.subsingleton_rationalCharacters
  refine ⟨fun y => ⟨_, hf y, ?_⟩, {0}, isCompact_singleton, ?_⟩
  · exact fun x hx => Set.mem_mul.mpr ⟨1, Subgroup.one_mem _, x, hx, one_mul x⟩
  intro x hx
  refine ⟨1, by simpa using hx, ?_⟩
  change ambientHeight jv _ = 0
  apply DFunLike.ext
  intro χ
  rw [Subsingleton.elim χ 0, map_zero]
  rfl

variable {A : Type t} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A] [FiniteDimensional ℝ A]
  (p : RealCharacterDual F (R.component i).G →ₗ[ℝ] A)

theorem FiniteSupportBounds.projected (hG : IsConnectedReductive G)
    (hp : ∀ x : relativeHeight j, p x.val = 0 → x = 0)
    {V : Finset (Place F)} (hv : Sum.inr v ∈ geometricPlaces V j)
    {Z : Subgroup (R.factorPoints i (.inr v))} {f : R.factorPoints i (.inr v) → ℂ}
    (hf : R.FiniteSupportBounds i j v Z f)
    (hz : ∀ z ∈ Z, p (R.localHeight i (.inr v) z).toAdd = 0) :
    f ∈ heightSupport Z (fun x => p (R.localHeight i (.inr v) x).toAdd) := by
  obtain ⟨hs, B, hB, ho⟩ := hf
  have hm := connectedReductiveFieldExtensionStatement F (FiniteCompletion F v) (R.component i).G
    (R.component i).reductive
  have hg := connectedReductiveFieldExtensionStatement F (FiniteCompletion F v) G hG
  rw [mem_heightSupport]
  intro K hK
  have hfin := finite_jointHeight bv j p hm hg ((mem_geometricPlaces V j _).mp hv).2.2.1 hp hK hB
  choose C hC hsub using hs
  refine ⟨_, hfin.isCompact_biUnion (fun y _ => hC y), ?_⟩
  rintro x ⟨hx, hk⟩
  obtain ⟨z, hxz, hb⟩ := ho x hx
  let y := R.factorHeight i v (z.val * x)
  have hy : projectedDual bv p y ∈ K := by
    change p (finiteHeight v (R.component i).G
      (rationalPoints.map ((R.localization (.inr v)).component i).iso.inv (z.val * x))) ∈ K
    rw [← localHeight_eq_finiteHeight, map_mul, toAdd_mul, map_add,
      hz z.val z.property, zero_add]
    exact hk
  obtain ⟨z', hz', a, ha, he⟩ := Set.mem_mul.mp (hsub y ⟨hxz, rfl⟩)
  refine Set.mem_mul.mpr ⟨z.val⁻¹ * z', Z.mul_mem (Z.inv_mem z.property) hz', a, ?_, ?_⟩
  · exact Set.mem_iUnion₂.mpr ⟨y, ⟨⟨hy, hb⟩, _, rfl⟩, ha⟩
  rw [mul_assoc, he, inv_mul_cancel_left]

end Finite

/-- Bounds for a factor indexed by a place. Only the finite case can be
selected by `splittingCoordinates`. -/
def SupportBoundsAt : ∀ w, Subgroup (R.factorPoints i w) → (R.factorPoints i w → ℂ) → Prop
  | .inl _, _, _ => False
  | .inr v, Z, f => R.FiniteSupportBounds i j v Z f

/-- Compact support on each fibre of the full finite-place height. -/
def CompactFibresAt : ∀ w, (R.factorPoints i w → ℂ) → Prop
  | .inl _, _ => False
  | .inr v, f => ∀ y, IsCompact (tsupport f ∩ R.factorHeight i v ⁻¹' {y})

variable (V : Finset (Place F))
  {A : Type t} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A] [FiniteDimensional ℝ A]
  (p : RealCharacterDual F (R.component i).G →ₗ[ℝ] A)
  {E : ∀ w : R.splittingCoordinates i j V, Submodule ℂ (R.factorPoints i w.val.val → ℂ)}
  {B : ∀ w : V, Submodule ℂ (R.factorPoints i w.val → ℂ)}

private theorem supportBoundsAt_projected (hG : IsConnectedReductive G)
    (hp : ∀ x : relativeHeight j, p x.val = 0 → x = 0)
    (w : Place F) (hw : w ∈ geometricPlaces V j)
    (Z : Subgroup (R.factorPoints i w)) (f : R.factorPoints i w → ℂ)
    (hf : R.SupportBoundsAt i j w Z f)
    (hz : ∀ z ∈ Z, p (R.localHeight i w z).toAdd = 0) :
    f ∈ heightSupport Z (fun x => p (R.localHeight i w x).toAdd) := by
  cases w with
  | inl _ => exact False.elim hf
  | inr v => exact FiniteSupportBounds.projected R i j v p hG hp hw hf hz

/-- From local bounds in the full p-adic character dual to support over
compact sets of projected *total* height. -/
theorem singlePlaceSpan_projected (hG : IsConnectedReductive G)
    (hp : ∀ x : relativeHeight j, p x.val = 0 → x = 0)
    (Z : ∀ w : V, Subgroup (R.factorPoints i w.val))
    (hz : ∀ w : V, ∀ z ∈ Z w, p (R.localHeight i w.val z).toAdd = 0)
    (he : ∀ w, ∀ f ∈ E w, R.SupportBoundsAt i j w.val.val (Z w) f)
    (hb : ∀ w, ∀ f ∈ B w, HasCompactSupportModulo (Z w) f) :
    singlePlaceSpan (R.splittingCoordinates i j V) E B ≤
      heightSupport (Subgroup.pi Set.univ Z) (fun x => p (R.height V i x).toAdd) := by
  let H (w : V) (x : R.factorPoints i w.val) := p (R.localHeight i w.val x).toAdd
  have hsum : (fun x => p (R.height V i x).toAdd) = sumHeight H := by
    funext x
    erw [height_eq_sumHeight]
    unfold sumHeight
    rw [map_sum]
  erw [hsum]
  apply singlePlaceSpan_le_heightSupport _ _ _ hb
  · have := finiteDimensional_height (R.component i).reductive
    exact fun w => p.continuous_of_finiteDimensional.comp (R.continuous_localHeight i w.val)
  · intro w z hz' x
    dsimp only [H]
    rw [map_mul, toAdd_mul, map_add, hz w z hz', zero_add]
  intro w f hf
  exact supportBoundsAt_projected R i j V p hG hp w.val.val
    (Finset.mem_filter.mp w.property).2 (Z w) f (he w f hf) (hz w)

private theorem compactFibresAt_bounds (hG : IsSemisimple G)
    (w : Place F) (f : R.factorPoints i w → ℂ) (hf : R.CompactFibresAt i w f) :
    R.SupportBoundsAt i j w ⊥ f := by
  cases w with
  | inl _ => exact False.elim hf
  | inr v => exact finiteSupportBounds_semisimple R i j v hG hf

/-- Semisimple ambient group and trivial central data. Compactness for the
ordinary factors and fibrewise compactness at the distinguished coordinate
suffice for compactness on every adelic height fibre. -/
theorem singlePlaceSpan_compact (hG : IsSemisimple G)
    (he : ∀ w, ∀ f ∈ E w, R.CompactFibresAt i w.val.val f)
    (hb : ∀ w, ∀ f ∈ B w, HasCompactSupport f)
    {f : R.ComponentPoints V (R.indices V i) → ℂ}
    (hf : f ∈ singlePlaceSpan (R.splittingCoordinates i j V) E B)
    (y : RealCharacterDual F (R.component i).G) :
    IsCompact (tsupport f ∩ (fun x => (R.height V i x).toAdd) ⁻¹' {y}) := by
  have := finiteDimensional_height (R.component i).reductive
  let Z (w : V) : Subgroup (R.factorPoints i w.val) := ⊥
  have hz : ∀ w : V, ∀ z ∈ Z w, LinearMap.id (R := ℝ) (R.localHeight i w.val z).toAdd = 0 := by
    intro w z hz'
    rw [Subgroup.mem_bot.mp hz', map_one]
    rfl
  have hs := singlePlaceSpan_projected R i j V LinearMap.id hG.isConnectedReductive
    (fun x hx => Subtype.ext hx) Z hz
    (E := E) (B := B) (fun w g hg => compactFibresAt_bounds R i j hG _ g (he w g hg))
    (fun w g hg => hasCompactSupportModulo_bot_iff.mpr (hb w g hg)) hf
  have hz' : Subgroup.pi Set.univ Z = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply Subgroup.mem_bot.mpr
    funext w
    exact Subgroup.mem_bot.mp (hx w (Set.mem_univ w))
  rw [hz'] at hs
  refine heightSupport_bot_fibre (H := fun x => (R.height V i x).toAdd) hs ?_ y
  simp_rw [height_eq_sumHeight, sumHeight]
  exact continuous_finsetSum _ (fun w _ =>
    (R.continuous_localHeight i w.val).comp (continuous_apply w))

end Langlands.Stabilization.Geometric.GlobalKGroup
