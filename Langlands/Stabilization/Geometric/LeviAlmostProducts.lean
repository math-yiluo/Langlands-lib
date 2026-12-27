import Langlands.Stabilization.Geometric.LeviArchProducts
import Langlands.Stabilization.Geometric.LeviFiniteLevel
import Langlands.Topology.LocallyProfiniteProof

/-! # Almost compact representatives on a full product of Levi components -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.HarishChandraSchwartz Filter Topology
open scoped CategoryTheory.MonObj Classical Pointwise

universe u

namespace Langlands.Stabilization.Geometric.GeometricTests

/-- Local constancy and compact support modulo a central subgroup suffice
when central translates act by scalars. The scalars need not be unitary. -/
theorem level_of_scalar_translates {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    {Z : Subgroup X} (hz : Z ≤ Subgroup.center X) {f : X → ℂ}
    (hl : IsLocallyConstant f) (he : ∀ z ∈ Z, ∃ a : ℂ, ∀ x, f (z * x) = a * f x)
    (hc : HasCompactSupportModulo Z f) :
    ∃ K : CompactOpenSubgroup X, IsBiInvariant K.toSubgroup f := by
  obtain ⟨C, hC, hs⟩ := hc
  have hu : ∀ᶠ p in 𝓝 ((1 : X), (1 : X)), ∀ x ∈ C, f (p.1 * x * p.2) = f x := by
    refine hC.eventually_forall_of_forall_eventually fun c _ => ?_
    have h := (IsLocallyConstant.iff_eventually_eq f).mp hl c
    have ht : Tendsto (fun p : (X × X) × X => p.1.1 * p.2 * p.1.2)
        (𝓝 ((1, 1), c)) (𝓝 c) := by
      have hm : Continuous (fun p : (X × X) × X => p.1.1 * p.2 * p.1.2) :=
        (continuous_fst.fst.mul continuous_snd).mul continuous_fst.snd
      simpa using hm.tendsto ((1, 1), c)
    have hr : Tendsto (fun p : (X × X) × X => p.2) (𝓝 ((1, 1), c)) (𝓝 c) :=
      continuous_snd.tendsto _
    filter_upwards [ht.eventually h, hr.eventually h] with p a b using a.trans b.symm
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨L, hL, hsub⟩ :=
    ((Langlands.Topology.LocallyProfiniteProof.vanDantzig X).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 (U ∩ V) (inter_mem hU hV)
  have key : ∀ a ∈ L, ∀ b ∈ L, ∀ x, f x ≠ 0 → f (a * x * b) = f x := by
    intro a ha b hb x hx
    obtain ⟨z, hz', c, hc', rfl⟩ := Set.mem_mul.mp (hs (subset_closure hx))
    obtain ⟨r, hr⟩ := he z hz'
    have eq : f (a * c * b) = f c :=
      h (show (a, b) ∈ U ×ˢ V from ⟨(hsub ha).1, (hsub hb).2⟩) c hc'
    rw [← mul_assoc a, Subgroup.mem_center_iff.mp (hz hz') a, mul_assoc z,
      mul_assoc z, hr, eq, hr]
  refine ⟨⟨L, hL⟩, fun a ha b hb x => ?_⟩
  by_cases hx : f x = 0
  · by_cases hax : f (a * x * b) = 0
    · exact hax.trans hx.symm
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel_right] using
      (key _ (L.inv_mem ha) _ (L.inv_mem hb) _ hax).symm
  exact key a ha b hb x hx

attribute [local instance] Component.pointTopology partTopology domainTopology
  GlobalKGroup.factorPoints_isTopologicalGroup GlobalKGroup.factorPoints_t2Space
  GlobalKGroup.factorPoints_locallyCompactSpace GlobalKGroup.factorPoints_totallyDisconnectedSpace

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
  {V : Finset (Place F)} {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G}
  (ζ : W.Character) (K : ArchCompact W V) (i : M.Index)

def componentCentral (V : Finset (Place F)) (j : M.Indices V) :
    Submodule ℂ (M.ComponentPoints V j → ℂ) where
  carrier := {f | ∀ x (z : W.Points V),
    f (W.embedAt V j z * x) = (ζ.onPlaces V z : ℂ)⁻¹ * f x}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x z
    rw [Pi.add_apply, hf, hg, Pi.add_apply, mul_add]
  smul_mem' := by
    intro c f hf x z
    rw [Pi.smul_apply, hf, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The same function has one finite level, a finite archimedean type,
and compact representatives modulo the central height kernel above
each compact set of real heights. -/
def almostCompactComponent : Submodule ℂ (M.ComponentPoints V (M.indices V i) → ℂ) :=
  componentCentral ζ V (M.indices V i) ⊓ (K.regular (M.indices V i) ⊓
    (M.finiteSmooth i V ⊓ heightSupport (W.heightKernel i V) (fun x => (M.height V i x).toAdd)))

def FactorCentral (w : V) (f : M.factorPoints i w.val → ℂ) : Prop :=
  ∀ x (z : W.LocalPoints w.val),
    f (rationalPoints.map ((W.localTorus w.val).embed ((M.localization w.val).index i)) z * x) =
      (ζ.localCharacter w.val z : ℂ)⁻¹ * f x

def OrdinaryFactor (w : V) (f : M.factorPoints i w.val → ℂ) : Prop :=
  HasCompactSupportModulo (W.factorImage i w.val) f ∧
    ∃ g, HeckeFactor ζ K w g ∧ ∀ x, f x = g ⟨M.indices V i w, x⟩

variable {ζ K i}

theorem OrdinaryFactor.central {w : V} {f : M.factorPoints i w.val → ℂ}
    (h : OrdinaryFactor ζ K i w f) : FactorCentral ζ i w f := by
  obtain ⟨-, g, hg, he⟩ := h
  intro x z
  rw [he, he]
  exact hg.central ((M.localization w.val).index i) x z

theorem OrdinaryFactor.level {v : FinitePlace F} {hv : Sum.inr v ∈ V}
    {f : M.factorPoints i (.inr v) → ℂ} (h : OrdinaryFactor ζ K i ⟨.inr v, hv⟩ f) :
    ∃ L : CompactOpenSubgroup (M.factorPoints i (.inr v)), IsBiInvariant L.toSubgroup f := by
  have hz : W.factorImage i (.inr v) ≤ Subgroup.center _ :=
    RationalTest.center_le (W.localTorus (.inr v)) ((M.localization (.inr v)).index i)
  refine level_of_scalar_translates hz ?_ ?_ h.1
  · obtain ⟨-, g, hg, he⟩ := h
    rw [funext he]
    exact (IsLocallyConstant.iff_eventually_eq _).mpr (hg.smooth _)
  rintro _ ⟨z, rfl⟩
  exact ⟨(ζ.localCharacter (.inr v) z : ℂ)⁻¹, fun x => h.central x z⟩

variable {m : GlobalLeviEmbedding M G}
  {E : ∀ w : M.splittingCoordinates i (m.map i) V,
    Submodule ℂ (M.factorPoints i w.val.val → ℂ)}
  {B : ∀ w : V, Submodule ℂ (M.factorPoints i w.val → ℂ)}

theorem almostCompact_products (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (c : m.Center Z W)
    (he : ∀ w, ∀ f ∈ E w,
      M.SupportBoundsAt i (m.map i) w.val.val (W.factorImage i w.val.val) f ∧
        FactorCentral ζ i w.val f)
    (ha : ∀ (v : FinitePlace F) (hv : Sum.inr v ∈ V)
      (h : (⟨.inr v, hv⟩ : V) ∈ M.splittingCoordinates i (m.map i) V),
      ∀ f ∈ E ⟨⟨.inr v, hv⟩, h⟩, f ∈ (M.factorHeightChart i v).ac)
    (hb : ∀ w, ∀ f ∈ B w, OrdinaryFactor ζ K i w f)
    {g : M.ComponentPoints V (M.indices V i) → ℂ}
    (hg : g ∈ singlePlaceSpan (M.splittingCoordinates i (m.map i) V) E B) :
    m.SupportedProducts V i W g ∧ g ∈ almostCompactComponent ζ K i := by
  have hs : m.SupportedProducts V i W g :=
    ⟨E, B, fun w f h => (he w f h).1, fun w f h => (hb w f h).1, hg⟩
  let P := componentCentral ζ V (M.indices V i) ⊓ (K.regular (M.indices V i) ⊓ M.finiteSmooth i V)
  suffices h : singlePlaceSpan (M.splittingCoordinates i (m.map i) V) E B ≤ P from
    ⟨hs, (h hg).1, (h hg).2.1, (h hg).2.2, hs.heightKernelSupport i hV c⟩
  apply singlePlaceSpan_le
  intro u f hu ho
  refine ⟨?_, ?_, ?_⟩
  · intro x z
    change (∏ w : V, f w (rationalPoints.map
      ((W.localTorus w.val).embed (M.indices V i w)) (z w) * x w)) =
      ((∏ w : V, ζ.localCharacter w.val (z w) : ℂˣ) : ℂ)⁻¹ * ∏ w : V, f w (x w)
    rw [Units.coe_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases hw : w = u.val
    · subst w
      exact (he u _ hu).2 _ _
    exact (hb w _ (ho w hw)).central _ _
  · apply K.regular_prod (M.indices V i) f
    intro w
    by_cases hw : w = u.val
    · subst w
      rcases u with ⟨⟨v | v, hv⟩, h⟩
      · exact False.elim (he _ _ hu).1
      obtain ⟨L, hL⟩ := (ha v hv h _ hu).1
      exact K.regular_finite (M.indices V i) v hv hL.isLocallyConstant
    obtain ⟨-, a, h, eq⟩ := hb w _ (ho w hw)
    rw [funext eq]
    exact h.regular (M.indices V i)
  · apply M.product_finiteSmooth i V
    intro v hv
    by_cases e : (⟨.inr v, hv⟩ : V) = u.val
    · obtain ⟨u, h⟩ := u
      change (⟨.inr v, hv⟩ : V) = u at e
      subst u
      exact (ha v hv h _ hu).1
    exact (hb _ _ (ho _ e)).level

def almostCompact (ζ : W.Character) (K : ArchCompact W V) : Submodule ℂ (M.Points V → ℂ) :=
  ⨅ k : M.Index, (almostCompactComponent ζ K k).comap
    (LinearMap.pi fun x => LinearMap.proj ⟨M.indices V k, x⟩)

theorem mem_almostCompact {f : M.Points V → ℂ} :
    f ∈ almostCompact ζ K ↔
      ∀ k, (fun x => f ⟨M.indices V k, x⟩) ∈ almostCompactComponent ζ K k :=
  Submodule.mem_iInf _

theorem almostCompact_restrict (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hW : ∀ j z, W.embedAt V j z ∈ W.domain V j)
    (c : m.Center Z W) {f : M.Points V → ℂ} (hf : f ∈ almostCompact ζ K)
    (hs : ∀ k, m.SupportedProducts V k W (fun x => f ⟨M.indices V k, x⟩)) :
    f ∘ forgetHeight W V ∈ (hecke ζ V hV hW K).space := by
  have h : ∀ j : M.Indices V,
      (fun x => f ⟨j, x⟩) ∈ componentCentral ζ V j ⊓ K.regular j := by
    intro j
    obtain ⟨k, e⟩ := M.onto V j
    change M.indices V k = j at e
    subst j
    exact ⟨(mem_almostCompact.mp hf k).1, (mem_almostCompact.mp hf k).2.1⟩
  obtain ⟨hr, ht⟩ := ArchCompact.regular_restrict (K := K) (g := f) fun j => (h j).2
  exact ⟨fun j x z => (h j).1 x.val z, hr,
    GlobalLeviEmbedding.compactSupportMod_of_supportedProducts V c hs, ht⟩

end Langlands.Stabilization.Geometric.GeometricTests
