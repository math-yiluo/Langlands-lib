import Langlands.Stabilization.Geometric.ComponentSupport
import Langlands.Stabilization.Geometric.LocalCentralEpsilon

/-! # Support bounds for local representatives on a factor at a finite place -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary
open Langlands.HarmonicAnalysis Langlands.HarishChandraSchwartz
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open scoped CategoryTheory.MonObj Pointwise

universe u w t

namespace Langlands.Stabilization.Geometric.GlobalKGroup

attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] (R : GlobalKGroup F) (i : R.Index)
  {G : GroupScheme (Spec (CommRingCat.of F))} (j : (R.component i).G ⟶ G) (v : FinitePlace F)

local instance : ValuativeRel (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).valuativeRel
local instance : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).localField

local notation "bv" => (algebraBaseMap F (FiniteCompletion F v))
local notation "Gv" => (Functor.obj (GroupScheme.baseChange bv) G)
local notation "jv" => (CategoryTheory.Functor.map (GroupScheme.baseChange bv) j)
set_option quotPrecheck false in
local notation "Xv" => (R.factorPoints i (Sum.inr v))
set_option quotPrecheck false in
local notation "Hv" => (RealCharacterDual (FiniteCompletion F v)
  (Functor.obj (GroupScheme.baseChange bv) (R.component i).G))

/-- At a finite place the bounds of `SupportBoundsAt` are those of `FiniteSupportBounds`. -/
theorem supportBoundsAt_inr (Z : Subgroup Xv) (f : Xv → ℂ) :
    R.SupportBoundsAt i j (.inr v) Z f ↔ R.FiniteSupportBounds i j v Z f :=
  Iff.rfl

theorem factorHeight_mul (x y : Xv) :
    R.factorHeight i v (x * y) = R.factorHeight i v x + R.factorHeight i v y := by
  simp only [factorHeight, padicHeight, map_mul]
  erw [map_mul]
  rfl

theorem factorHeight_one : R.factorHeight i v 1 = 0 := by
  simp only [factorHeight, padicHeight, map_one]
  erw [map_one]
  rfl

/-- The full p-adic height of the factor, as a homomorphism. -/
def factorHeightHom : Additive Xv →+ Hv where
  toFun g := R.factorHeight i v g.toMul
  map_zero' := R.factorHeight_one i v
  map_add' x y := R.factorHeight_mul i v x.toMul y.toMul

/-- The height chart of the factor whose height is the full p-adic height, when that height is
locally constant. -/
def factorChart (hloc : IsLocallyConstant (R.factorHeight i v)) : HeightChart Xv Hv where
  linear := R.factorHeightHom i v
  origin := 0
  loc := hloc

theorem factorChart_height (hloc : IsLocallyConstant (R.factorHeight i v)) (g : Xv) :
    (R.factorChart i v hloc).height g = R.factorHeight i v g :=
  zero_add _

/-- The two bounds from compact closed support on each fibre of the p-adic height and from a
central translate in the support with ambient height in a compact set. -/
theorem finiteSupportBounds_of_fibres (Z : Subgroup Xv) {f : Xv → ℂ}
    (hfib : ∀ y, IsCompact (tsupport f ∩ R.factorHeight i v ⁻¹' {y}))
    {S : Set (RealCharacterDual (FiniteCompletion F v) Gv)} (hS : IsCompact S)
    (htr : ∀ x ∈ tsupport f, ∃ z : Z, z.val * x ∈ tsupport f ∧
      ambientHeight jv (R.factorHeight i v (z.val * x)) ∈ S) :
    R.FiniteSupportBounds i j v Z f :=
  ⟨fun y => ⟨_, hfib y, fun x hx => Set.mem_mul.mpr ⟨1, Z.one_mem, x, hx, one_mul x⟩⟩,
    S, hS, htr⟩

/-- The closed support of an equivariant function is stable under left translation by `Z`. -/
theorem mul_mem_tsupport_factor [ContinuousMul Xv] {Z : Subgroup Xv} {ζ : Z →* Circle}
    {f : Xv → ℂ} (hf : IsEquivariant Z ζ f) (z : Z) {x : Xv} (hx : x ∈ tsupport f) :
    z.val * x ∈ tsupport f := by
  have h : tsupport f ⊆ (fun y => z.val * y) ⁻¹' tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport f).preimage (continuous_const.mul continuous_id))
    intro y hy
    apply subset_tsupport
    change f (z.val * y) ≠ 0
    rw [← norm_ne_zero_iff, hf.norm_apply]
    exact norm_ne_zero_iff.mpr hy
  exact h hx

/-- An equivariant function with compact support modulo `Z` satisfies the two bounds, when the
p-adic height is locally constant. -/
theorem finiteSupportBounds_of_hasCompactSupportModulo [ContinuousMul Xv]
    (hloc : IsLocallyConstant (R.factorHeight i v)) {Z : Subgroup Xv} {ζ : Z →* Circle}
    {f : Xv → ℂ} (he : IsEquivariant Z ζ f) (hf : HasCompactSupportModulo Z f) :
    R.FiniteSupportBounds i j v Z f := by
  obtain ⟨C, hC, hfC⟩ := hf
  have hfin : (R.factorHeight i v '' C).Finite := by
    have h := finite_height_image (R.factorChart i v hloc) hC
    have heq : (R.factorChart i v hloc).height = R.factorHeight i v :=
      funext (R.factorChart_height i v hloc)
    rwa [heq] at h
  refine ⟨fun _ => ⟨C, hC, Set.inter_subset_left.trans hfC⟩,
    (fun y => ambientHeight jv y) '' (R.factorHeight i v '' C), (hfin.image _).isCompact, ?_⟩
  intro x hx
  obtain ⟨z, hz, c, hc, rfl⟩ := Set.mem_mul.mp (hfC hx)
  have hzc : (⟨z, hz⟩⁻¹ : Z).val * (z * c) = c := by simp
  refine ⟨⟨z, hz⟩⁻¹, mul_mem_tsupport_factor R i v he _ hx, ?_⟩
  rw [hzc]
  exact ⟨_, ⟨c, hc, rfl⟩, rfl⟩

theorem finiteSupportBounds_zero (Z : Subgroup Xv) : R.FiniteSupportBounds i j v Z 0 :=
  ⟨fun _ => ⟨∅, isCompact_empty, by simp⟩, ∅, isCompact_empty, by simp⟩

theorem FiniteSupportBounds.add [ContinuousMul Xv] {Z : Subgroup Xv} {ζ : Z →* Circle}
    {f g : Xv → ℂ} (hfe : IsEquivariant Z ζ f) (hge : IsEquivariant Z ζ g)
    (hf : R.FiniteSupportBounds i j v Z f) (hg : R.FiniteSupportBounds i j v Z g) :
    R.FiniteSupportBounds i j v Z (f + g) := by
  obtain ⟨hf₁, Bf, hBf, hf₂⟩ := hf
  obtain ⟨hg₁, Bg, hBg, hg₂⟩ := hg
  refine ⟨fun y => ?_, Bf ∪ Bg, hBf.union hBg, fun x hx => ?_⟩
  · obtain ⟨Cf, hCf, hsf⟩ := hf₁ y
    obtain ⟨Cg, hCg, hsg⟩ := hg₁ y
    refine ⟨Cf ∪ Cg, hCf.union hCg, fun x hx => ?_⟩
    rcases tsupport_add f g hx.1 with h | h
    · exact Set.mul_subset_mul_left Set.subset_union_left (hsf ⟨h, hx.2⟩)
    · exact Set.mul_subset_mul_left Set.subset_union_right (hsg ⟨h, hx.2⟩)
  · rcases tsupport_add f g hx with h | h
    · obtain ⟨z, -, hb⟩ := hf₂ x h
      exact ⟨z, mul_mem_tsupport_factor R i v (hfe.add hge) z hx, Or.inl hb⟩
    · obtain ⟨z, -, hb⟩ := hg₂ x h
      exact ⟨z, mul_mem_tsupport_factor R i v (hfe.add hge) z hx, Or.inr hb⟩

theorem FiniteSupportBounds.smul [ContinuousMul Xv] {Z : Subgroup Xv} {ζ : Z →* Circle}
    {f : Xv → ℂ} (hfe : IsEquivariant Z ζ f) (hf : R.FiniteSupportBounds i j v Z f) (c : ℂ) :
    R.FiniteSupportBounds i j v Z (c • f) := by
  obtain ⟨hf₁, B, hB, hf₂⟩ := hf
  refine ⟨fun y => ?_, B, hB, fun x hx => ?_⟩
  · obtain ⟨C, hC, hs⟩ := hf₁ y
    exact ⟨C, hC, fun x hx => hs ⟨tsupport_smul_subset_right (fun _ => c) f hx.1, hx.2⟩⟩
  · obtain ⟨z, -, hb⟩ := hf₂ x (tsupport_smul_subset_right (fun _ => c) f hx)
    exact ⟨z, mul_mem_tsupport_factor R i v (hfe.smul c) z hx, hb⟩

/-- The `ζ⁻¹`-equivariant functions on the factor that satisfy the two bounds of
`FiniteSupportBounds`. -/
def finiteSupportSubmodule [ContinuousMul Xv] (Z : Subgroup Xv) (ζ : Z →* Circle) :
    Submodule ℂ (Xv → ℂ) where
  carrier := {f | IsEquivariant Z ζ f ∧ R.FiniteSupportBounds i j v Z f}
  zero_mem' := ⟨isEquivariant_zero, R.finiteSupportBounds_zero i j v Z⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, FiniteSupportBounds.add R i j v hf.1 hg.1 hf.2 hg.2⟩
  smul_mem' := fun c _ hf => ⟨hf.1.smul c, FiniteSupportBounds.smul R i j v hf.1 hf.2 c⟩

theorem mem_finiteSupportSubmodule [ContinuousMul Xv] {Z : Subgroup Xv} {ζ : Z →* Circle}
    {f : Xv → ℂ} :
    f ∈ R.finiteSupportSubmodule i j v Z ζ ↔
      IsEquivariant Z ζ f ∧ R.FiniteSupportBounds i j v Z f :=
  Iff.rfl

section Representatives

variable [IsTopologicalGroup (R.factorPoints i (Sum.inr v))] [T2Space (R.factorPoints i (Sum.inr v))]
  [LocallyCompactSpace (R.factorPoints i (Sum.inr v))]
  [TotallyDisconnectedSpace (R.factorPoints i (Sum.inr v))]

/-- An equivariant almost compact class whose orbital values vanish at the classes no central
translate of which has ambient height in a compact set `S` is the class of an element of
`finiteSupportSubmodule`. -/
theorem exists_representative_finiteSupportBounds {D : HeightChart Xv Hv}
    (hD : ∀ g, D.height g = R.factorHeight i v g) {Idx : Type w} (O : OrbitalChart D Idx)
    (Z : Subgroup Xv) (ζ : Z →* Circle) {S : Set (RealCharacterDual (FiniteCompletion F v) Gv)}
    (hS : IsCompact S) (x : (centralTests O Z ζ).Q)
    (hx : ∀ k, (∀ z : Z, ambientHeight jv (O.ht k + D.linear (Additive.ofMul z.val)) ∉ S) →
      (centralTests O Z ζ).eval k x = 0) :
    ∃ φ : centralAc D Z ζ, (centralTests O Z ζ).classOf φ = x ∧
      (∃ K : CompactOpenSubgroup Xv, IsBiInvariant K.toSubgroup φ.val.val) ∧
      φ.val.val ∈ R.finiteSupportSubmodule i j v Z ζ := by
  obtain ⟨φ, hφ, he, hK, hfib, -, htr⟩ :=
    exists_centralRepresentative_ambientHeight O (fun y => ambientHeight jv y) S x hx
  have heq : D.height = R.factorHeight i v := funext hD
  rw [heq] at hfib htr
  exact ⟨φ, hφ, hK, (R.mem_finiteSupportSubmodule i j v).mpr
    ⟨he, R.finiteSupportBounds_of_fibres i j v Z hfib hS htr⟩⟩

/-- Linear representatives of a linear map to the equivariant almost compact classes whose
values vanish outside the classes with a central translate of bounded ambient height. -/
theorem exists_linear_representatives {D : HeightChart Xv Hv}
    (hD : ∀ g, D.height g = R.factorHeight i v g) {Idx : Type w} (O : OrbitalChart D Idx)
    (Z : Subgroup Xv) (ζ : Z →* Circle) {H : Type t} [AddCommGroup H] [Module ℂ H]
    (ε : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (hε : ∀ f, ∃ S : Set (RealCharacterDual (FiniteCompletion F v) Gv), IsCompact S ∧
      ∀ k, (∀ z : Z, ambientHeight jv (O.ht k + D.linear (Additive.ofMul z.val)) ∉ S) →
        (centralTests O Z ζ).eval k (ε f) = 0) :
    ∃ r : H →ₗ[ℂ] centralAc D Z ζ, (∀ f, (centralTests O Z ζ).classOf (r f) = ε f) ∧
      ∀ f, (r f).val.val ∈ R.finiteSupportSubmodule i j v Z ζ := by
  let b := Module.Free.chooseBasis ℂ H
  have hrep : ∀ k, ∃ φ : centralAc D Z ζ, (centralTests O Z ζ).classOf φ = ε (b k) ∧
      φ.val.val ∈ R.finiteSupportSubmodule i j v Z ζ := fun k => by
    obtain ⟨S, hS, hv⟩ := hε (b k)
    obtain ⟨φ, hφ, -, hm⟩ := R.exists_representative_finiteSupportBounds i j v hD O Z ζ hS _ hv
    exact ⟨φ, hφ, hm⟩
  choose φ hφ hm using hrep
  have hcl : (centralTests O Z ζ).classOf ∘ₗ b.constr ℂ φ = ε :=
    b.ext fun k => by
      rw [LinearMap.comp_apply, Module.Basis.constr_basis]
      exact hφ k
  have hL : Submodule.span ℂ (Set.range b) ≤ (R.finiteSupportSubmodule i j v Z ζ).comap
      (D.ac.subtype ∘ₗ (centralAc D Z ζ).subtype ∘ₗ b.constr ℂ φ) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show (b.constr ℂ φ (b k)).val.val ∈ R.finiteSupportSubmodule i j v Z ζ
    rw [Module.Basis.constr_basis]
    exact hm k
  refine ⟨b.constr ℂ φ, fun f => LinearMap.congr_fun hcl f, fun f => ?_⟩
  have hf : f ∈ Submodule.span ℂ (Set.range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  exact hL hf

/-- Every orbital class of a test with compact support modulo `Z` is, as an equivariant almost
compact class, the class of a test in `centralCompact` that satisfies the two bounds. -/
theorem exists_compact_representative {D : HeightChart Xv Hv}
    (hD : ∀ g, D.height g = R.factorHeight i v g) {Z : Subgroup Xv} {ζ : Z →* Circle}
    {Idx : Type w} [SMul Z Idx] (O : OrbitalChart D Idx) (hZ : IsCentralTranslation O Z ζ) {S : Set Idx}
    (hS : ∀ k, ∃ (z : Z) (l : Idx), l ∈ S ∧ z • l = k) (c : (centralCompactTests O Z ζ S).Q) :
    ∃ φ : centralCompact D Z ζ,
      centralCompactToCentral O hZ hS c = (centralTests O Z ζ).classOf
        (Submodule.inclusion (centralCompact_le_centralAc D Z ζ) φ) ∧
      φ.val.val ∈ R.finiteSupportSubmodule i j v Z ζ := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ c
  have hloc : IsLocallyConstant (R.factorHeight i v) := by
    have h : IsLocallyConstant D.height := D.loc.comp fun a => D.origin + a
    rwa [show D.height = R.factorHeight i v from funext hD] at h
  obtain ⟨he, hc⟩ := mem_centralCompact.mp φ.property
  exact ⟨φ, rfl, (R.mem_finiteSupportSubmodule i j v).mpr
    ⟨he, R.finiteSupportBounds_of_hasCompactSupportModulo i j v hloc he hc⟩⟩

/-- Linear representatives of corrected classes. Suppose `ε f + κ f` is, for every `f`, the
image of an orbital class of tests with compact support modulo `Z`, as in
`centralEpsilon_construction`. Then `ε f + κ f` is the class of `r f` for a linear map `r` to
`centralCompact`, and every `r f` satisfies the two bounds. -/
theorem exists_linear_corrected_representatives {D : HeightChart Xv Hv}
    (hD : ∀ g, D.height g = R.factorHeight i v g) {Z : Subgroup Xv} {ζ : Z →* Circle}
    {Idx : Type w} [SMul Z Idx] (O : OrbitalChart D Idx) (hZ : IsCentralTranslation O Z ζ) {S : Set Idx}
    (hS : ∀ k, ∃ (z : Z) (l : Idx), l ∈ S ∧ z • l = k) {H : Type t} [AddCommGroup H]
    [Module ℂ H] (ε κ : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (hε : ∀ f, ε f + κ f ∈ LinearMap.range (centralCompactToCentral O hZ hS)) :
    ∃ r : H →ₗ[ℂ] centralCompact D Z ζ,
      (∀ f, (centralTests O Z ζ).classOf
        (Submodule.inclusion (centralCompact_le_centralAc D Z ζ) (r f)) = ε f + κ f) ∧
      ∀ f, (r f).val.val ∈ R.finiteSupportSubmodule i j v Z ζ := by
  let b := Module.Free.chooseBasis ℂ H
  have hrep : ∀ k, ∃ φ : centralCompact D Z ζ, (centralTests O Z ζ).classOf
      (Submodule.inclusion (centralCompact_le_centralAc D Z ζ) φ) = ε (b k) + κ (b k) :=
    fun k => by
      obtain ⟨c, hc⟩ := hε (b k)
      obtain ⟨φ, hφ, -⟩ := R.exists_compact_representative i j v hD O hZ hS c
      exact ⟨φ, hφ.symm.trans hc⟩
  choose φ hφ using hrep
  have hcl : (centralTests O Z ζ).classOf ∘ₗ
      Submodule.inclusion (centralCompact_le_centralAc D Z ζ) ∘ₗ b.constr ℂ φ = ε + κ :=
    b.ext fun k => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.Basis.constr_basis]
      exact hφ k
  have hloc : IsLocallyConstant (R.factorHeight i v) := by
    have h : IsLocallyConstant D.height := D.loc.comp fun a => D.origin + a
    rwa [show D.height = R.factorHeight i v from funext hD] at h
  refine ⟨b.constr ℂ φ, fun f => LinearMap.congr_fun hcl f, fun f => ?_⟩
  obtain ⟨he, hc⟩ := mem_centralCompact.mp (b.constr ℂ φ f).property
  exact (R.mem_finiteSupportSubmodule i j v).mpr
    ⟨he, R.finiteSupportBounds_of_hasCompactSupportModulo i j v hloc he hc⟩

end Representatives

end Langlands.Stabilization.Geometric.GlobalKGroup
