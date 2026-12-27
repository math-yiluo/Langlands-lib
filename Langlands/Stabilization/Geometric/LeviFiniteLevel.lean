import Langlands.Stabilization.Geometric.LocalFactorTopology
import Langlands.Stabilization.Geometric.CentralHeightLift
import Langlands.TraceFormula.Ordinary.Nonarchimedean

/-! # A common finite level on the entire product of local Levi components -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula.Ordinary Langlands.HarishChandraSchwartz
open scoped CategoryTheory.MonObj Classical Pointwise

universe u

namespace Langlands.Stabilization.Geometric

theorem level_of_central_support {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    {Z : Subgroup X} (hz : Z ≤ Subgroup.center X) (ω : Hecke.SmoothUnitaryCharacter Z)
    {f : X → ℂ} (hl : IsLocallyConstant f) (he : IsEquivariant Z ω.toMonoidHom f)
    (hc : HasCompactSupportModulo Z f) :
    ∃ K : CompactOpenSubgroup X, IsBiInvariant K.toSubgroup f := by
  let : Z.Normal := Subgroup.normal_of_le_center hz
  have hcl := Hecke.CentralCharacterTest.isClopen_quotientSupport_of_equivariant (ω := ω) hl he
  obtain ⟨C, hC, hs⟩ := hc
  have hq : IsCompact (Hecke.CentralCharacterTest.quotientSupport Z f) := by
    refine (hC.image (QuotientGroup.continuous_mk (N := Z))).of_isClosed_subset hcl.isClosed ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, h, y, hy, rfl⟩ := hs (subset_closure hx)
    refine ⟨y, hy, ?_⟩
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).mpr h, one_mul]
  exact CentralCharacterTest.exists_isBiInvariant hz
    (⟨f, hl, hq, he⟩ : Hecke.CentralCharacterTest Z ω)

namespace GlobalKGroup

attribute [local instance] Component.pointTopology factorPoints_isTopologicalGroup
  factorPoints_t2Space factorPoints_locallyCompactSpace factorPoints_totallyDisconnectedSpace

variable {F : Type u} [Field F] [NumberField F] (M : GlobalKGroup F)
  (i : M.Index) (V : Finset (Place F))

/-- A tuple of compact open subgroups at the finite places of `V`. -/
abbrev FiniteLevel := ∀ v : FinitePlace F, Sum.inr v ∈ V →
  CompactOpenSubgroup (M.factorPoints i (.inr v))

def FiniteLevel.Contains (K : M.FiniteLevel i V)
    (x : M.ComponentPoints V (M.indices V i)) : Prop :=
  (∀ (v : NumberField.InfinitePlace F) (h : Sum.inl v ∈ V), x ⟨.inl v, h⟩ = 1) ∧
    ∀ (v : FinitePlace F) (h : Sum.inr v ∈ V), x ⟨.inr v, h⟩ ∈ (K v h).toSubgroup

def FiniteLevel.group (K : M.FiniteLevel i V) :
    Subgroup (M.ComponentPoints V (M.indices V i)) where
  carrier := {x | K.Contains M i V x}
  one_mem' := ⟨fun _ _ => rfl, fun v h => (K v h).toSubgroup.one_mem⟩
  mul_mem' {x y} hx hy := by
    refine ⟨fun v h => ?_, fun v h => (K v h).toSubgroup.mul_mem (hx.2 v h) (hy.2 v h)⟩
    rw [Pi.mul_apply, hx.1 v h, hy.1 v h, one_mul]
  inv_mem' {x} hx := by
    refine ⟨fun v h => ?_, fun v h => (K v h).toSubgroup.inv_mem (hx.2 v h)⟩
    rw [Pi.inv_apply, hx.1 v h, inv_one]

/-- Uniform bi-invariance in the finite directions, with the same level
at every height and every archimedean argument. -/
def finiteSmooth : Submodule ℂ (M.ComponentPoints V (M.indices V i) → ℂ) where
  carrier := {f | ∃ K : M.FiniteLevel i V, IsBiInvariant (K.group M i V) f}
  zero_mem' := by
    have hk (v : FinitePlace F) : Nonempty (CompactOpenSubgroup (M.factorPoints i (.inr v))) := by
      obtain ⟨K, -, -⟩ := exists_isBiInvariant_schwartzBruhat
        (0 : HarmonicAnalysis.SchwartzBruhat (M.factorPoints i (.inr v))) ⊤
      exact ⟨K⟩
    exact ⟨fun v _ => (hk v).some, isBiInvariant_zero _⟩
  add_mem' := by
    rintro f g ⟨K, hf⟩ ⟨L, hg⟩
    let J : M.FiniteLevel i V := fun v h => (K v h).inf (L v h)
    have hk : J.group M i V ≤ K.group M i V := fun _ h =>
      ⟨h.1, fun v hv => (K v hv).inf_le_left (L v hv) (h.2 v hv)⟩
    have hl : J.group M i V ≤ L.group M i V := fun _ h =>
      ⟨h.1, fun v hv => (K v hv).inf_le_right (L v hv) (h.2 v hv)⟩
    exact ⟨J, (hf.mono hk).add (hg.mono hl)⟩
  smul_mem' := by
    rintro a f ⟨K, hf⟩
    exact ⟨K, hf.smul a⟩

theorem product_finiteSmooth (f : ∀ w : V, M.factorPoints i w.val → ℂ)
    (h : ∀ (v : FinitePlace F) (hv : Sum.inr v ∈ V),
      ∃ K : CompactOpenSubgroup (M.factorPoints i (.inr v)),
        IsBiInvariant K.toSubgroup (f ⟨.inr v, hv⟩)) :
    (fun x => ∏ w : V, f w (x w)) ∈ M.finiteSmooth i V := by
  choose K hK using h
  refine ⟨K, fun a ha b hb x => Finset.prod_congr rfl ?_⟩
  rintro ⟨w | v, hv⟩ _
  · simp only [Pi.mul_apply, ha.1 w hv, hb.1 w hv, one_mul, mul_one]
  · exact hK v hv _ (ha.2 v hv) _ (hb.2 v hv) _

variable {s : Finset V}
  {E : ∀ v : s, Submodule ℂ (M.factorPoints i v.val.val → ℂ)}
  {B : ∀ v : V, Submodule ℂ (M.factorPoints i v.val → ℂ)}

theorem singlePlaceSpan_finiteSmooth (Z : GlobalCentralTorus M)
    (ω : ∀ v : FinitePlace F, Hecke.SmoothUnitaryCharacter (Z.factorImage i (.inr v)))
    (he : ∀ (v : FinitePlace F) (hv : Sum.inr v ∈ V) (h : (⟨.inr v, hv⟩ : V) ∈ s),
      ∀ f ∈ E ⟨⟨.inr v, hv⟩, h⟩, f ∈ (M.factorHeightChart i v).ac)
    (hb : ∀ (v : FinitePlace F) (hv : Sum.inr v ∈ V), ∀ f ∈ B ⟨.inr v, hv⟩,
      IsLocallyConstant f ∧ IsEquivariant (Z.factorImage i (.inr v)) (ω v).toMonoidHom f ∧
        HasCompactSupportModulo (Z.factorImage i (.inr v)) f) :
    singlePlaceSpan s E B ≤ M.finiteSmooth i V := by
  apply singlePlaceSpan_le
  intro u f hu hother
  apply M.product_finiteSmooth i V
  intro v hv
  by_cases e : (⟨.inr v, hv⟩ : V) = u.val
  · obtain ⟨u, h⟩ := u
    change (⟨.inr v, hv⟩ : V) = u at e
    subst u
    exact (he v hv h _ hu).1
  obtain ⟨hl, hz, hc⟩ := hb v hv _ (hother _ e)
  have hZ : Z.factorImage i (.inr v) ≤ Subgroup.center _ :=
    RationalTest.center_le (Z.localTorus (.inr v)) ((M.localization (.inr v)).index i)
  exact level_of_central_support hZ (ω v) hl hz hc

end GlobalKGroup
end Langlands.Stabilization.Geometric
