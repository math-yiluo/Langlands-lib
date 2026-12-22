import Langlands.Stabilization.Geometric.RelativePlaces
import Langlands.Stabilization.Geometric.HeightSupport
import Langlands.Endoscopy.LocalHeight
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.Global.AdelicCharacterLog
import Langlands.Global.CompletionPadic
import Langlands.GroupScheme.SimplyConnected.SemisimpleFieldExtensionProof
import Langlands.GroupScheme.Reductive.TitsIndexSplitRankProof

/-! # Compact sets of projected heights at finite places -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Endoscopy Langlands.Plancherel
open Langlands.TraceFormula.Ordinary
open scoped CategoryTheory.MonObj Pointwise

universe u v
namespace Langlands.Stabilization.Geometric

section Characters

variable {k : Type u} [Field k] {M : GroupScheme (Spec (CommRingCat.of k))}

private theorem coordinates_injective {I : Type*} (b : Module.Basis I ℤ (rationalCharacters M)) :
    Function.Injective (LinearMap.pi fun i => dualEval k M (b i)) := by
  intro x y h
  have he : AddMonoidHom.toIntLinearMap x = AddMonoidHom.toIntLinearMap y := by
    apply b.ext
    intro i
    exact congrFun h i
  exact DFunLike.ext _ _ fun c => DFunLike.congr_fun he c

theorem finiteDimensional_height (hM : IsConnectedReductive M) :
    FiniteDimensional ℝ (RealCharacterDual k M) := by
  obtain ⟨hfree, hfin⟩ := rationalCharacterLattice k M hM
  exact FiniteDimensional.of_injective _
    (coordinates_injective (Module.Free.chooseBasis ℤ (rationalCharacters M)))

private theorem finite_scaled_int (c : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    (K ∩ Set.range (fun z : ℤ => c * z)).Finite := by
  by_cases hc : c = 0
  · subst c
    simp
    exact (Set.finite_singleton _).subset Set.inter_subset_right
  have h := hK.image (show Continuous (fun x : ℝ => x / c) from continuous_id.div_const c)
  obtain ⟨a, ha⟩ := h.bddBelow
  obtain ⟨b, hb⟩ := h.bddAbove
  apply ((Set.finite_Icc ⌈a⌉ ⌊b⌋).image (fun z : ℤ => c * z)).subset
  rintro _ ⟨hx, z, rfl⟩
  have hz : (z : ℝ) ∈ (fun x : ℝ => x / c) '' K :=
    ⟨_, hx, mul_div_cancel_left₀ _ hc⟩
  exact ⟨z, ⟨Int.ceil_le.mpr (ha hz), Int.le_floor.mpr (hb hz)⟩, rfl⟩

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

/-- The logarithmic height in the topology of pointwise convergence on characters. -/
def padicHeight (M : GroupScheme (Spec (CommRingCat.of k))) (x : rationalPoints M) :
    RealCharacterDual k M := (localHeight M x).toAdd

theorem finite_padicHeight (hM : IsConnectedReductive M)
    {K : Set (RealCharacterDual k M)} (hK : IsCompact K) :
    (K ∩ Set.range (padicHeight M)).Finite := by
  classical
  obtain ⟨hfree, hfin⟩ := rationalCharacterLattice k M hM
  let b := Module.Free.chooseBasis ℤ (rationalCharacters M)
  let c := -Real.log (LocalField.residueCardinality k : ℝ)
  have h := Set.Finite.pi' fun i =>
    finite_scaled_int c (hK.image (continuous_dualEval k M (b i)))
  refine Set.Finite.of_injOn ?_ (coordinates_injective b).injOn h
  rintro _ ⟨hx, x, rfl⟩ i
  refine ⟨⟨_, hx, rfl⟩, (rationalCharacterValuation M x).toAdd (b i), ?_⟩
  change c * _ = (localHeight M x).toAdd (b i)
  rw [localHeight_apply, rationalNormLogarithm_eq_intValuation]

end Characters

private theorem equivariant_tsupport {X : Type*} [Group X] [TopologicalSpace X]
    [ContinuousMul X] {Z : Subgroup X} {ζ : Z →* Circle} {f : X → ℂ}
    (hf : IsEquivariant Z ζ f) (z : Z) {x : X} (hx : x ∈ tsupport f) :
    z.val * x ∈ tsupport f := by
  have h : tsupport f ⊆ (fun y => z.val * y) ⁻¹' tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport f).preimage (continuous_const.mul continuous_id))
    intro y hy
    apply subset_tsupport
    change f (z.val * y) ≠ 0
    rw [← norm_ne_zero_iff, hf.norm_apply]
    exact norm_ne_zero_iff.mpr hy
  exact h hx

section Projections

variable {F k : Type u} [Field F] [Field k]
  {M G : GroupScheme (Spec (CommRingCat.of F))}
  {A : Type v} [AddCommGroup A] [Module ℝ A]
  (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of F))
  (i : M ⟶ G) (p : RealCharacterDual F M →ₗ[ℝ] A)

local notation "Mv" => (Functor.obj (GroupScheme.baseChange b) M)
local notation "Gv" => (Functor.obj (GroupScheme.baseChange b) G)
local notation "iv" => (CategoryTheory.Functor.map (GroupScheme.baseChange b) i)

/-- The local-to-global map, followed by a projection which can remove
central directions. -/
def projectedDual : RealCharacterDual k Mv →ₗ[ℝ] A :=
  p.comp (show RealCharacterDual k Mv →ₗ[ℝ] RealCharacterDual F M from projectHeight b M)

/-- The pair of projected global Levi height and local ambient height. -/
def jointHeight : RealCharacterDual k Mv →ₗ[ℝ] A × RealCharacterDual k Gv :=
  (projectedDual b p).prod (ambientHeight iv)

theorem jointHeight_injective (hr : Function.Injective (projectRelative b i))
    (hp : ∀ x : relativeHeight i, p x.val = 0 → x = 0) :
    Function.Injective (jointHeight b i p) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have he := LinearMap.mem_ker.mp hx
  have hxv : ambientHeight iv x = 0 := congrArg Prod.snd he
  let y : relativeHeight iv := ⟨x, LinearMap.mem_ker.mpr hxv⟩
  have hy : projectRelative b i y = 0 := hp _ (congrArg Prod.fst he)
  have hz : y = 0 := hr (hy.trans (map_zero _).symm)
  exact congrArg Subtype.val hz

variable [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]
  [T2Space A] [FiniteDimensional ℝ A]
  [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem finite_jointHeight (hM : IsConnectedReductive Mv) (hG : IsConnectedReductive Gv)
    (hr : Function.Injective (projectRelative b i))
    (hp : ∀ x : relativeHeight i, p x.val = 0 → x = 0)
    {K : Set A} {B : Set (RealCharacterDual k Gv)} (hK : IsCompact K) (hB : IsCompact B) :
    ((jointHeight b i p ⁻¹' (K ×ˢ B)) ∩ Set.range (padicHeight Mv)).Finite := by
  have := finiteDimensional_height hG
  obtain ⟨L, hL⟩ := (jointHeight b i p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (jointHeight_injective b i p hr hp))
  have h := (hK.prod hB).image L.continuous_of_finiteDimensional
  apply (finite_padicHeight hM h).subset
  rintro x ⟨hx, hx'⟩
  exact ⟨⟨_, hx, DFunLike.congr_fun hL x⟩, hx'⟩

/-- Projected support of a local representative whose ambient heights are
bounded after central translation. -/
theorem heightSupport_projected
    [TopologicalSpace (rationalPoints Mv)] [ContinuousMul (rationalPoints Mv)]
    (hM : IsConnectedReductive Mv) (hG : IsConnectedReductive Gv)
    (hr : Function.Injective (projectRelative b i))
    (hp : ∀ x : relativeHeight i, p x.val = 0 → x = 0)
    {Z : Subgroup (rationalPoints Mv)} {ζ : Z →* Circle} {f : rationalPoints Mv → ℂ}
    (hf : IsEquivariant Z ζ f)
    (hz : ∀ z : Z, projectedDual b p (padicHeight Mv z.val) = 0)
    (hs : ∀ y, IsCompact (tsupport f ∩ padicHeight Mv ⁻¹' {y}))
    {B : Set (RealCharacterDual k Gv)} (hB : IsCompact B)
    (ho : ∀ x ∈ tsupport f, ∃ z : Z, ambientHeight iv (padicHeight Mv (z.val * x)) ∈ B) :
    f ∈ heightSupport Z (projectedDual b p ∘ padicHeight Mv) := by
  rw [mem_heightSupport]
  intro K hK
  have hfin := finite_jointHeight b i p hM hG hr hp hK hB
  refine ⟨_, hfin.isCompact_biUnion (fun y _ => hs y), ?_⟩
  rintro x ⟨hx, hk⟩
  obtain ⟨z, hoz⟩ := ho x hx
  have hz' : padicHeight Mv (z.val * x) = padicHeight Mv z.val + padicHeight Mv x := by
    unfold padicHeight
    rw [map_mul]
    rfl
  have he : projectedDual b p (padicHeight Mv (z.val * x)) ∈ K := by
    rw [hz', map_add, hz, zero_add]
    exact hk
  refine Set.mem_mul.mpr ⟨z.val⁻¹, Z.inv_mem z.property, z.val * x, ?_, inv_mul_cancel_left _ _⟩
  exact Set.mem_iUnion₂.mpr ⟨padicHeight Mv (z.val * x),
    ⟨⟨he, hoz⟩, _, rfl⟩, equivariant_tsupport hf z hx, rfl⟩

end Projections

section FinitePlace

variable {F : Type u} [Field F] [NumberField F]
  {M G : GroupScheme (Spec (CommRingCat.of F))} (v : FinitePlace F)

local instance : ValuativeRel (FiniteCompletion F v) := (CompletionPadic.topologicalData v).valuativeRel
local instance : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).localField

local notation "bv" => (algebraBaseMap F (FiniteCompletion F v))
local notation "Mv" => (Functor.obj (GroupScheme.baseChange bv) M)
local notation "Gv" => (Functor.obj (GroupScheme.baseChange bv) G)

/-- For semisimple ambient group and trivial central data, no ambient
support bound has to be imposed at a place in the splitting sum. -/
theorem heightSupport_semisimple [TopologicalSpace (rationalPoints Mv)]
    (i : M ⟶ G) (hM : IsConnectedReductive M) (hG : IsSemisimple G)
    {V : Finset (Place F)} (hv : Sum.inr v ∈ geometricPlaces V i)
    {f : rationalPoints Mv → ℂ}
    (hs : ∀ y, IsCompact (tsupport f ∩ padicHeight Mv ⁻¹' {y})) :
    f ∈ heightSupport ⊥ (projectedDual bv (LinearMap.id (M := RealCharacterDual F M)) ∘
      padicHeight Mv) := by
  have := finiteDimensional_height hM
  have hm := connectedReductiveFieldExtensionStatement F (FiniteCompletion F v) M hM
  have hg := isSemisimpleFieldExtension F (FiniteCompletion F v) G hG
  have : Subsingleton (rationalCharacters Gv) := hg.subsingleton_rationalCharacters
  have hr : Function.Injective (projectRelative bv i) :=
    ((mem_geometricPlaces V i _).mp hv).2.2.1
  rw [mem_heightSupport]
  intro K hK
  have hfin := finite_jointHeight bv i LinearMap.id hm hg.isConnectedReductive hr
    (fun x hx => Subtype.ext hx) hK (isCompact_singleton (x := (0 : RealCharacterDual
      (FiniteCompletion F v) Gv)))
  refine ⟨_, hfin.isCompact_biUnion (fun y _ => hs y), ?_⟩
  rintro x ⟨hx, hk⟩
  refine Set.mem_mul.mpr ⟨1, Subgroup.one_mem _, x, ?_, one_mul _⟩
  refine Set.mem_iUnion₂.mpr ⟨padicHeight Mv x, ⟨⟨hk, ?_⟩, _, rfl⟩, hx, rfl⟩
  change ambientHeight ((GroupScheme.baseChange bv).map i) (padicHeight Mv x) = 0
  apply DFunLike.ext
  intro χ
  rw [Subsingleton.elim χ 0, map_zero]
  rfl

end FinitePlace

end Langlands.Stabilization.Geometric
