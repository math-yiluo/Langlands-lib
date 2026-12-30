import Langlands.HarmonicAnalysis.Distribution.OrbitSeparation
import Langlands.HarmonicAnalysis.Distribution.SupportedDescentCovarianceProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedDensityReduction
import Mathlib.Order.Zorn

/-! # Density from orbital values for actions with locally closed orbits -/

noncomputable section

namespace Langlands.HarmonicAnalysis.Distribution

open Hecke.TestFunction MulAction TopologicalSpace FiniteOrbitVanishingProof

universe u v

/-- Test vanishing for all covariant distributions from orbital distributions
on the orbits with positive stabilizer character. -/
def OrbitDensityStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    (X : Type v) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [SecondCountableTopology X]
    [MulAction G X] [ContinuousSMul G X],
    (∀ x : X, IsLocallyClosed (orbit G x)) →
    ∀ ω : G →* ℂˣ, IsLocallyConstant ω → ∀ R : Submodule ℂ (SchwartzBruhat X),
    (∀ (g : G) (f : SchwartzBruhat X), pullback (Homeomorph.smul g) f - (ω g : ℂ) • f ∈ R) →
    (∀ x : X, PositiveStabilizer ω x → ∃ L ∈ supportedOn (orbit G x),
      x ∈ support L ∧ ∀ f ∈ R, L f = 0) →
    ∀ T : Distribution X, (∀ g : G, pushforward (Homeomorph.smul g) T = (ω g : ℂ) • T) →
      ∀ f ∈ R, T f = 0

namespace OrbitDensity

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    {X : Type v} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X]

private def relations (ω : G →* ℂˣ) (R : Submodule ℂ (SchwartzBruhat X)) : Prop :=
  ∀ (g : G) (f : SchwartzBruhat X), pullback (Homeomorph.smul g) f - (ω g : ℂ) • f ∈ R

private def covers (ω : G →* ℂˣ) (R : Submodule ℂ (SchwartzBruhat X)) : Prop :=
  ∀ x : X, PositiveStabilizer ω x → ∃ L ∈ supportedOn (orbit G x),
    x ∈ support L ∧ ∀ f ∈ R, L f = 0

variable {ω : G →* ℂˣ} {R N : Submodule ℂ (SchwartzBruhat X)}

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G]
  [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] in
private theorem transforms (h : relations ω R) (S : Distribution X) (hs : ∀ f ∈ R, S f = 0) :
    ∀ g : G, pushforward (Homeomorph.smul g) S = (ω g : ℂ) • S := by
  intro g
  ext f
  exact sub_eq_zero.mp (by simpa only [map_sub, map_smul] using hs _ (h g f) :
    S (pullback (Homeomorph.smul g) f) - (ω g : ℂ) • S f = 0)

private theorem separated (hw : IsLocallyConstant ω) (hr : relations ω R) (hc : covers ω R)
    (hn : relations ω N) {ι : Type v} (q : X → ι → Bool) (hq : Continuous q)
    (hi : ∀ g : G, ∀ x : X, q (g • x) = q x)
    (hs : ∀ x y, q x = q y → y ∈ orbit G x) : R ≤ N := by
  intro f hf
  by_contra hnot
  obtain ⟨T, ht, hT⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hkill (g) (hg : g ∈ N) : T g = 0 := by
    have : T g ∈ N.map T := Submodule.mem_map_of_mem hg
    rwa [hT, Submodule.mem_bot] at this
  apply ht
  refine eq_zero_of_fiberwise (fun g : G => Homeomorph.smul g) (fun g => (ω g : ℂ))
    q hq hi f ?_ T (transforms hn T hkill)
  intro c S hS hcov
  let U := LinearMap.ker (Module.Dual.eval ℂ (SchwartzBruhat X) f)
  refine characterSpanning G X ω hw (q ⁻¹' {c}) (isClosed_singleton.preimage hq)
    ?_ ?_ U ?_ S hS hcov
  · intro g x hx
    rw [Set.mem_preimage, hi]
    exact hx
  · apply Set.Subsingleton.finite
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact Quotient.sound (hs y x ((show q y = c from hy).trans (show q x = c from hx).symm))
  · intro x _ hx
    obtain ⟨L,hL,hxL,hl⟩ := hc x hx
    exact ⟨L, hl f hf, supportedOn_mono subset_closure hL, hxL, transforms hr L hl⟩

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G]
  [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [ContinuousSMul G X] in
private theorem minimal (G : Type u) [Group G] [MulAction G X]
    (R N : Submodule ℂ (SchwartzBruhat X)) :
    ∃ C : SubMulAction G X, IsClosed (C : Set X) ∧
      (∀ f ∈ R, (∀ x ∈ C, f x = 0) → f ∈ N) ∧
      ∀ B : Set X, IsClosed B → (∀ (g : G) (x : X), x ∈ B → g • x ∈ B) →
        (∀ f ∈ R, (∀ x ∈ B, f x = 0) → f ∈ N) → B ⊆ C → (C : Set X) ⊆ B := by
  let S := {B : Set X | IsClosed B ∧ (∀ (g : G) (x : X), x ∈ B → g • x ∈ B) ∧
    ∀ f ∈ R, (∀ x ∈ B, f x = 0) → f ∈ N}
  have hall : Set.univ ∈ S := by
    refine ⟨isClosed_univ, fun _ _ _ => Set.mem_univ _, fun f _ h => ?_⟩
    have he : f = 0 := by ext x; exact h x (Set.mem_univ x)
    exact he ▸ N.zero_mem
  suffices ∃ B, B ⊆ Set.univ ∧ Minimal (· ∈ S) B by
    obtain ⟨B, -, ⟨hb, hi, hn⟩, hmin⟩ := this
    exact ⟨⟨B, fun g _ => hi g _⟩, hb, hn, fun _ h i p => hmin ⟨h,i,p⟩⟩
  refine zorn_superset_nonempty S ?_ _ hall
  intro c hcs hchain hc
  let : Nonempty c := hc.to_subtype
  let t : c → Set X := Subtype.val
  have hcl (i : c) : IsClosed (t i) := (hcs i.property).1
  refine ⟨⋂ i, t i, ⟨isClosed_iInter hcl, ?_, ?_⟩, fun b hb => Set.iInter_subset t ⟨b,hb⟩⟩
  · intro g x hx
    exact Set.mem_iInter.mpr fun i => (hcs i.property).2.1 g x (Set.mem_iInter.mp hx i)
  · intro f hf hz
    have hd : Disjoint (Function.support f) (⋂ i, t i) :=
      Set.disjoint_left.mpr fun x hx h => hx (hz x h)
    have hdir : Directed (· ⊇ ·) t := by
      intro i j
      rcases hchain.total i.property j.property with hij | hji
      · exact ⟨i, Set.Subset.rfl, hij⟩
      · exact ⟨j, hji, Set.Subset.rfl⟩
    obtain ⟨i, hi⟩ := (isCompact_support f).elim_directed_family_closed t hcl hd hdir
    exact (hcs i.property).2.2 f hf fun x hx => not_ne_iff.mp fun hn =>
      Set.disjoint_left.mp hi hn hx

section Subspaces

variable (C : SubMulAction G X)

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [ContinuousSMul G X]
  [TopologicalSpace G] in
private theorem covers_open (hC : IsOpen (C : Set X)) (hc : covers ω R) :
    covers ω (R.comap (SchwartzBruhat.extendZero hC)) := by
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  intro x hx
  obtain ⟨L, hL, hxL, hl⟩ := hc x.val fun g hg => hx g (Subtype.ext hg)
  let e := SchwartzBruhat.extendZero hC
  let E : Distribution C := L.comp e
  refine ⟨E, ?_, ?_, fun f hf => hl _ hf⟩
  · intro f hf
    apply hL (e f)
    rintro _ ⟨g,rfl⟩
    exact (SchwartzBruhat.extendZero_apply_subtype hC f (g • x)).trans
      (hf (g • x) ⟨g,rfl⟩)
  · let U := (Subtype.val '' (support E)ᶜ : Set X)
    have hU : IsOpen U := hC.isOpenMap_subtype_val _ (isClosed_support E).isOpen_compl
    have hLU : L ∈ supportedOn Uᶜ := by
      intro f hf
      obtain ⟨ψ, hψ⟩ := exists_extension_eq e (SchwartzBruhat.extendZero_apply_subtype hC)
        (fun f _ => SchwartzBruhat.extendZero_apply_of_not_mem hC f) f fun y hy =>
          hf y (by rintro ⟨z, -, rfl⟩; exact hy z.property)
      rw [← hψ]
      apply mem_supportedOn_support E ψ
      intro z hz
      rw [← SchwartzBruhat.extendZero_apply_subtype hC ψ z]
      change e ψ z.val = 0
      rw [hψ]
      apply hf
      rintro ⟨a,ha,he⟩
      exact ha ((Subtype.ext he : a = z).symm ▸ hz)
    by_contra hn
    exact support_subset_of_mem_supportedOn hU.isClosed_compl hLU hxL ⟨x,hn,rfl⟩

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [ContinuousSMul G X]
  [TopologicalSpace G] in
private theorem covers_closed (hC : IsClosed (C : Set X)) (hc : covers ω R) :
    covers ω (R.map (SchwartzBruhat.restrictClosed hC)) := by
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  intro x hx
  obtain ⟨L, hL, hxL, hl⟩ := hc x.val fun g hg => hx g (Subtype.ext hg)
  let r := SchwartzBruhat.restrictClosed hC
  have hr : Function.Surjective r := SchwartzBruhat.closedRestrictionSurjective X _ hC
  have hLC : L ∈ supportedOn (C : Set X) := supportedOn_mono (by
    rintro _ ⟨g,rfl⟩
    exact (g • x).property) hL
  obtain ⟨E,he⟩ := exists_descent r (SchwartzBruhat.restrictClosed_apply hC) hr L hLC
  refine ⟨E, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨k,rfl⟩ := hr f
    rw [he]
    apply hL
    rintro _ ⟨g,rfl⟩
    exact hf (g • x) ⟨g,rfl⟩
  · have hle : L ∈ supportedOn (Subtype.val '' support E) := by
      intro f hf
      rw [← he]
      exact mem_supportedOn_support E _ fun a ha => hf _ ⟨a,ha,rfl⟩
    obtain ⟨a,ha,heq⟩ := support_subset_of_mem_supportedOn
      (hC.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_support E)) hle hxL
    exact (Subtype.ext heq : a = x) ▸ ha
  · rintro _ ⟨f,hf,rfl⟩
    exact (he f).trans (hl f hf)

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G]
  [LocallyCompactSpace X] [TotallyDisconnectedSpace X] in
private theorem relations_open (hC : IsOpen (C : Set X)) (h : relations ω R) :
    relations ω (R.comap (SchwartzBruhat.extendZero hC)) := by
  intro g f
  rw [Submodule.mem_comap, map_sub, map_smul, SchwartzBruhat.extendZero_pullback hC
    (Homeomorph.smul g) (Homeomorph.smul g) (fun _ => rfl)]
  exact h g _

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] in
private theorem relations_closed (hC : IsClosed (C : Set X)) (h : relations ω R) :
    relations ω (R.map (SchwartzBruhat.restrictClosed hC)) := by
  intro g f
  obtain ⟨k,rfl⟩ := SchwartzBruhat.closedRestrictionSurjective X _ hC f
  refine ⟨_, h g k, ?_⟩
  rw [map_sub, map_smul, SchwartzBruhat.restrictClosed_pullback hC
    (Homeomorph.smul g) (Homeomorph.smul g) (fun _ => rfl)]

end Subspaces

private theorem inclusion [SecondCountableTopology X]
    (ho : ∀ x : X, IsLocallyClosed (orbit G x))
    (hw : IsLocallyConstant ω) (hr : relations ω R) (hc : covers ω R)
    (hn : relations ω N) (hnr : N ≤ R) : R ≤ N := by
  obtain ⟨C, hC, h, hmin⟩ := minimal G R N
  rcases isEmpty_or_nonempty C with hem | hne
  · exact fun f hf => h f hf fun x hx => isEmptyElim (⟨x,hx⟩ : C)
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : ContinuousSMul G C := Topology.IsInducing.subtypeVal.continuousSMul continuous_id rfl
  let : SecondCountableTopology C := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hoC (x : C) : IsLocallyClosed (orbit G x) := by
    have heq : orbit G x = Subtype.val ⁻¹' orbit G x.val :=
      Set.ext fun _ => SubMulAction.mem_orbit_subMul_iff
    rw [heq]
    exact (ho x.val).preimage continuous_subtype_val
  obtain ⟨V, hV, ⟨v⟩, ι, q, hq, hi, hs⟩ := orbitSeparation G C hoC
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  let : ContinuousSMul G V := Topology.IsInducing.subtypeVal.continuousSMul continuous_id rfl
  let r := SchwartzBruhat.restrictClosed hC
  let e := SchwartzBruhat.extendZero hV
  have hle : (R.map r).comap e ≤ (N.map r).comap e := separated hw
    (relations_open V hV (relations_closed C hC hr))
    (covers_open V hV (covers_closed C hC hc))
    (relations_open V hV (relations_closed C hC hn)) q hq hi hs
  let B : Set X := Subtype.val '' (V : Set C)ᶜ
  have hb : IsClosed B := hC.isClosedEmbedding_subtypeVal.isClosedMap _ hV.isClosed_compl
  have hbi : ∀ (g : G) (x : X), x ∈ B → g • x ∈ B := by
    rintro g _ ⟨x,hx,rfl⟩
    refine ⟨g • x, ?_, rfl⟩
    intro hg
    apply hx
    have : g⁻¹ • (g • x) ∈ V := (g⁻¹ • (⟨g • x,hg⟩ : V)).property
    rwa [inv_smul_smul] at this
  have hbn (f) (hf : f ∈ R) (hz : ∀ x ∈ B, f x = 0) : f ∈ N := by
    obtain ⟨ψ,hψ⟩ := exists_extension_eq e (SchwartzBruhat.extendZero_apply_subtype hV)
      (fun f _ => SchwartzBruhat.extendZero_apply_of_not_mem hV f) (r f)
      (fun x hx => hz x.val ⟨x,hx,rfl⟩)
    have hmem : ψ ∈ (R.map r).comap e := ⟨f,hf,hψ.symm⟩
    obtain ⟨k,hk,hke⟩ := hle hmem
    have heq : r k = r f := hke.trans hψ
    have hd : f - k ∈ N := by
      apply h _ (R.sub_mem hf (hnr hk))
      intro x hx
      exact sub_eq_zero.mpr (congrArg (fun a : SchwartzBruhat C => a ⟨x,hx⟩) heq.symm)
    simpa only [sub_add_cancel] using N.add_mem hd hk
  have hcb := hmin B hb hbi hbn (by rintro _ ⟨a,-,rfl⟩; exact a.property)
  obtain ⟨a,ha,heq⟩ := hcb v.val.property
  exact (ha ((Subtype.ext heq : a = v.val).symm ▸ v.property)).elim

end OrbitDensity

/-- Remove an open part of a minimal closed obstruction by one-orbit localization. -/
theorem orbitDensity : OrbitDensityStatement.{u,v} := by
  intro G _ _ _ _ _ X _ _ _ _ _ _ _ ho ω hw R hr hc T ht
  let N := R ⊓ LinearMap.ker T
  have hn : OrbitDensity.relations ω N := by
    intro g f
    refine ⟨hr g f, LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub, map_smul, sub_eq_zero]
    exact congrArg (fun S : Distribution X => S f) (ht g)
  have hle : R ≤ N := OrbitDensity.inclusion ho hw hr hc hn inf_le_left
  exact fun _ hf => (hle hf).2

end Langlands.HarmonicAnalysis.Distribution
