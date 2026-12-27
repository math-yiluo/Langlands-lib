import Langlands.Stabilization.Ordinary.Spectral.OrbitalPeriodization
import Langlands.Stabilization.Local.CompactThetaExtension

/-! # Projection of central height fibres and compact lifts on each coset -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 900000

open Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]
  {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  {E : HeightChart G A} {D : HeightChart M B} {C : Subgroup G} {Z : Subgroup M}

/-- Compatibility of the ambient and Levi heights on a common central subgroup,
with compact central fibres required at the ambient group only. -/
structure CentralHeightProjection (E : HeightChart G A) (D : HeightChart M B)
    (C : Subgroup G) (Z : Subgroup M) where
  proj : B → A
  central : C → Z
  continuous : Continuous central
  onto : Function.Surjective central
  translate : ∀ (x : B) (c : C), proj (x + D.linear (Additive.ofMul (central c).val)) =
    proj x + E.linear (Additive.ofMul c.val)
  compact : ∀ a : A, IsCompact ((C : Set G) ∩ (fun g => E.linear (Additive.ofMul g)) ⁻¹' {a})

namespace CentralHeightProjection

variable (P : CentralHeightProjection E D C Z)

include P in
theorem compact_target (b : B) :
    IsCompact ((Z : Set M) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}) := by
  have h := (isCompact_shiftFibre E P.compact (P.proj 0) (P.proj b)).image P.continuous
  have h' : IsCompact {z : Z | D.linear (Additive.ofMul z.val) = b} := by
    refine h.of_isClosed_subset (((D.loc.comp_continuous continuous_subtype_val).isClopen_fiber
      b).isClosed) ?_
    rintro z hz
    obtain ⟨c, rfl⟩ := P.onto z
    refine ⟨c, ?_, rfl⟩
    change P.proj 0 + E.linear (Additive.ofMul c.val) = P.proj b
    rw [← P.translate, zero_add, show D.linear (Additive.ofMul (P.central c).val) = b from hz]
  rw [Subtype.isCompact_iff] at h'
  convert h' using 1
  ext g
  exact ⟨fun hg => ⟨⟨g, hg.1⟩, hg.2, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact ⟨z.property, hz⟩⟩

variable {Q : Type*} {q : B → Q} (hq : IsHeightProjection D Z q)

include hq in
theorem finite_on_coset (x : B) {S : Set A} (hs : S.Finite) :
    ({b | q x = q b} ∩ P.proj ⁻¹' S).Finite := by
  let u : C → B := fun c => x + D.linear (Additive.ofMul (P.central c).val)
  have hu : IsLocallyConstant u :=
    (D.loc.comp_continuous (continuous_subtype_val.comp P.continuous)).comp (x + ·)
  have hf (a : A) : (u '' shiftFibre E C (P.proj x) a).Finite := by
    let _ : TopologicalSpace B := ⊥
    have : DiscreteTopology B := ⟨rfl⟩
    exact ((isCompact_shiftFibre E P.compact (P.proj x) a).image hu.continuous).finite_of_discrete
  apply (hs.biUnion (fun a _ => hf a)).subset
  rintro b ⟨hb, hS⟩
  obtain ⟨z, hz⟩ := (hq x b).mp hb
  obtain ⟨c, rfl⟩ := P.onto z
  refine Set.mem_iUnion₂.mpr ⟨P.proj b, hS, c, ?_, hz⟩
  change P.proj x + E.linear (Additive.ofMul c.val) = P.proj b
  rw [← P.translate, hz]

variable [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
  {ι : Type*} {O : OrbitalChart D ι}

include hq in
theorem mem_cosetClasses {S : Set A} (hs : S.Finite) {a : O.almost.Q}
    (ha : ∀ i, P.proj (O.ht i) ∉ S → O.almost.eval i a = 0) : a ∈ cosetClasses O q := by
  obtain ⟨φ, hφ, _, _, h⟩ := exists_representative_ambientHeight O P.proj S a ha
  refine ⟨⟨φ, ?_⟩, hφ⟩
  intro x
  let R := {b | q x = q b} ∩ P.proj ⁻¹' S
  let w := R.indicator (1 : B → ℂ)
  have hw : (Function.support w).Finite :=
    (P.finite_on_coset hq x hs).subset Set.support_indicator_subset
  refine ⟨⟨D.cut w φ.val, ((D.almostCompact.1 _).mp φ.property).2 w hw⟩, ?_⟩
  intro g hg
  change w (D.height g) * φ.val g = φ.val g
  by_cases h0 : φ.val g = 0
  · rw [h0, mul_zero]
  have hm : D.height g ∈ R := ⟨hg, h g h0⟩
  rw [show w (D.height g) = 1 from Set.indicator_of_mem hm _, one_mul]

variable (T : SchwartzBruhat G →ₗ[ℂ] O.almost.Q)
  (hT : ∀ f b i, O.almost.eval i (T (E.compactCut b f)) =
    b (P.proj (O.ht i)) * O.almost.eval i (T f))

include hq hT in
theorem mem_of_height (f : SchwartzBruhat G) : T f ∈ cosetClasses O q := by
  apply P.mem_cosetClasses hq (finite_height_image E (TestFunction.isCompact_support f))
  intro i hi
  let a := P.proj (O.ht i)
  have hz : E.compactCut (point a) f = 0 := by
    apply Hecke.TestFunction.ext
    intro g
    change point a (E.height g) * f g = 0
    by_cases h : f g = 0
    · rw [h, mul_zero]
    have hn : E.height g ≠ a := fun e => hi ⟨g, h, e⟩
    simp [point, hn]
  have e := hT f (point a) i
  rw [hz, map_zero, map_zero] at e
  simpa only [point, a, ite_true, one_mul] using e.symm

/-- Restrict the codomain of a height-compatible map to classes that can
be periodized. -/
def restrict : SchwartzBruhat G →ₗ[ℂ] cosetClasses O q :=
  T.codRestrict _ (P.mem_of_height hq T hT)

end CentralHeightProjection

theorem mem_cosetClasses_of_almostHeight (M G : LeviChart)
    {C : Subgroup G.G} {Z : Subgroup M.G}
    (P : CentralHeightProjection G.height M.height C Z)
    {Q : Type*} {q : M.A → Q} (hq : IsHeightProjection M.height Z q)
    {T : SchwartzBruhat G.G →ₗ[ℂ] M.orb.almost.Q} (hT : M.AlmostHeight G P.proj T)
    (f : SchwartzBruhat G.G) : T f ∈ cosetClasses M.orb q :=
  P.mem_of_height hq T hT f

end Langlands.Stabilization.Ordinary.Spectral
