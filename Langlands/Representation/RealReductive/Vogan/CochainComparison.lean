import Langlands.Representation.RealReductive.Vogan.ZuckermanInfinitesimalCharacter

/-! # Comparison of injective resolutions of pair modules -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair.ModuleCochainComplex

universe u v u' v' w

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}

/-- A map of pair-module complexes. -/
structure Comparison (I J : ModuleCochainComplex.{u, v, w} P) where
  app : ∀ n, (I.term n).Space →ₗ[ℂ] (J.term n).Space
  int : ∀ n, (I.term n).Intertwines (J.term n) (app n)
  comm : ∀ n, (app (n + 1)).comp (I.d n) = (J.d n).comp (app n)

namespace Comparison

variable {I J T : ModuleCochainComplex.{u, v, w} P}

def comp (g : Comparison J T) (f : Comparison I J) : Comparison I T where
  app n := (g.app n).comp (f.app n)
  int n := (g.int n).comp (f.int n)
  comm n := by rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm,
    LinearMap.comp_assoc]

def identity (I : ModuleCochainComplex.{u, v, w} P) : Comparison I I where
  app _ := LinearMap.id
  int _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  comm _ := rfl

theorem maps_cycles (f : Comparison I J) (n : ℕ) {x : (I.term n).Space}
    (hx : x ∈ LinearMap.ker (I.d n)) : f.app n x ∈ LinearMap.ker (J.d n) := by
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← f.comm, LinearMap.comp_apply,
    LinearMap.mem_ker.mp hx, map_zero]

theorem maps_boundaries (f : Comparison I J) (n : ℕ) {x : (I.term n).Space}
    (hx : x ∈ I.boundaries n) : f.app n x ∈ J.boundaries n := by
  cases n with
  | zero =>
    rw [boundaries, Submodule.mem_bot] at hx
    rw [boundaries, Submodule.mem_bot, hx, map_zero]
  | succ n =>
    rw [boundaries] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨f.app n y, (LinearMap.congr_fun (f.comm n) y).symm⟩

/-- Extend across each successive image, keeping the condition on cycles
as the induction invariant. -/
theorem extend {X Y : ModuleRep.{u, v, w} P} {a : X.Space →ₗ[ℂ] (I.term 0).Space}
    {b : Y.Space →ₗ[ℂ] (J.term 0).Space} {r : X.Space →ₗ[ℂ] Y.Space}
    (ha : X.Intertwines (I.term 0) a) (hai : Function.Injective a)
    (ha0 : LinearMap.range a = LinearMap.ker (I.d 0))
    (he : ∀ n, LinearMap.range (I.d n) = LinearMap.ker (I.d (n + 1)))
    (hb : Y.Intertwines (J.term 0) b) (hb0 : LinearMap.range b ≤ LinearMap.ker (J.d 0))
    (hi : ∀ n, (J.term n).IsInjective) (hr : X.Intertwines Y r) :
    ∃ f : Comparison I J, (f.app 0).comp a = b.comp r := by
  let S (n : ℕ) := {f : (I.term n).Space →ₗ[ℂ] (J.term n).Space //
    (I.term n).Intertwines (J.term n) f ∧
    LinearMap.ker (I.d n) ≤ LinearMap.ker ((J.d n).comp f)}
  obtain ⟨f₀, hf₀, h₀⟩ := hi 0 X (I.term 0) a (b.comp r) ha hai (hb.comp hr)
  have hStart : LinearMap.ker (I.d 0) ≤ LinearMap.ker ((J.d 0).comp f₀) := by
    rw [← ha0]
    rintro _ ⟨x, rfl⟩
    change f₀ (a x) ∈ LinearMap.ker (J.d 0)
    exact hb0 ⟨r x, (LinearMap.congr_fun h₀ x).symm⟩
  have step (n : ℕ) (f : S n) : ∃ g : S (n + 1), g.val.comp (I.d n) = (J.d n).comp f.val := by
    obtain ⟨g, hg, h⟩ := (hi (n + 1)).extend_from_range (I.d_intertwines n)
      ((J.d_intertwines n).comp f.property.1) f.property.2
    refine ⟨⟨g, hg, ?_⟩, h⟩
    rw [← he n]
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, LinearMap.comp_assoc, h,
      ← LinearMap.comp_assoc, J.d_comp_d, LinearMap.zero_comp, LinearMap.zero_apply]
  let F : ∀ n, S n := Nat.rec (motive := S) ⟨f₀, hf₀, hStart⟩ (fun n f => (step n f).choose)
  exact ⟨⟨fun n => (F n).val, fun n => (F n).property.1,
    fun n => (step n (F n)).choose_spec⟩, h₀⟩

theorem rightAdjoint {i : P.RelativePairHom Q}
    {A B : ModuleCochainComplex.{u', v', w} Q}
    {c : ∀ n, (A.term n).Space →ₗ[ℂ] (I.term n).Space}
    {e : ∀ n, (B.term n).Space →ₗ[ℂ] (J.term n).Space}
    (hc : ∀ n, ModuleRep.IsRightAdjointValue i (I.term n) (A.term n) (c n))
    (hd : ∀ n, (c (n + 1)).comp (A.d n) = (I.d n).comp (c n))
    (he : ∀ n, ModuleRep.IsRightAdjointValue i (J.term n) (B.term n) (e n))
    (hk : ∀ n, (e (n + 1)).comp (B.d n) = (J.d n).comp (e n)) (f : Comparison I J) :
    ∃ g : Comparison A B, ∀ n, (e n).comp (g.app n) = (f.app n).comp (c n) := by
  choose g hg h using fun n => (hc n).lift_intertwiner (he n) (f.int n)
  refine ⟨⟨g, hg, fun n => ?_⟩, h⟩
  apply (he (n + 1)).intertwiner_ext ((hg _).comp (A.d_intertwines n))
    ((B.d_intertwines n).comp (hg n))
  rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc,
    f.comm, ← LinearMap.comp_assoc, hk, LinearMap.comp_assoc, LinearMap.comp_assoc, h]

end Comparison

/-- Comparison of injective resolutions with specified augmentations. -/
def CochainComparisonStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K]
    (L : Type v) [LieRing L] [LieAlgebra ℂ L] (P : HarishChandraPair K L)
    (I J : ModuleCochainComplex.{u, v, w} P) (X Y : ModuleRep.{u, v, w} P)
    (a : X.Space →ₗ[ℂ] (I.term 0).Space) (b : Y.Space →ₗ[ℂ] (J.term 0).Space)
    (r : X.Space →ₗ[ℂ] Y.Space), I.IsInjectiveResolution X → J.IsInjectiveResolution Y →
    X.Intertwines (I.term 0) a → Function.Injective a → LinearMap.range a = LinearMap.ker (I.d 0) →
    Y.Intertwines (J.term 0) b → LinearMap.range b = LinearMap.ker (J.d 0) → X.Intertwines Y r →
    ∃ f : Comparison I J, (f.app 0).comp a = b.comp r

theorem cochainComparison : CochainComparisonStatement.{u, v, w} := by
  intro K _ _ L _ _ P I J X Y a b r hI hJ ha hai ha0 hb hb0 hr
  obtain ⟨_, _, _, _, _, he⟩ := hI
  exact Comparison.extend ha hai ha0 he hb hb0.le hJ.1 hr

#check CochainComparisonStatement

end Langlands.Archimedean.HarishChandraPair.ModuleCochainComplex
