import Langlands.Stabilization.Geometric.RegularHeckeSeparation
import Langlands.Stabilization.Geometric.RegularHeckeSpan

/-! Independent regular rows across all stable classes of the height Hecke space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Langlands.Global Langlands.TraceFormula
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.DistributionBasis.RegularLifts
open GeometricTests OrbitalLift
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {δ ε : ζ.RegularStableClass V}

/-- One ordinary label in a regular stable class. -/
abbrev Label (ζ : W.Character) (V : Finset (Place F)) := Σ δ : ζ.RegularStableClass V, ↥δ.orbits

theorem class_eq {c : ζ.OrbitalClass V} (h : c ∈ δ.orbits) (h' : c ∈ ε.orbits) : δ = ε := by
  have sub {α β : ζ.RegularStableClass V} (ha : c ∈ α.orbits) (hb : c ∈ β.orbits) :
      α.orbits ⊆ β.orbits := by
    intro d hd
    obtain ⟨x,hx,_⟩ := HaarFamily.point_at_offset α 1 ⟨c,ha⟩
    obtain ⟨y,hy,_⟩ := HaarFamily.point_at_offset α 1 ⟨d,hd⟩
    exact β.complete c hb _ hx d _ hy (α.related c ha _ hx d hd _ hy)
  have he := Finset.Subset.antisymm (sub h h') (sub h' h)
  cases δ
  cases ε
  congr

theorem label_injective : Function.Injective (fun b : Label ζ V => b.2.val) := by
  rintro ⟨α,c⟩ ⟨β,d⟩ (e : c.val = d.val)
  have he := class_eq c.property (show c.val ∈ β.orbits by rw [e]; exact d.property)
  subst β
  exact congrArg (Sigma.mk α) (Subtype.ext e)

theorem point_mem (L : RegularLifts δ) (c : ↥δ.orbits) :
    (⟨L.component c,(L.point c).val⟩ : M.Points V) ∈ c.val.val := by
  rw [← L.represents]
  exact W.mem_orbit _ _ _

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hz : ∀ j z, W.embedAt V j z ∈ W.domain V j) (K : ArchCompact W V)
    (L : ∀ δ : ζ.RegularStableClass V, RegularLifts δ)

/-- The individual measured orbital forms before stable summation. -/
def ordinary (b : Label ζ V) : (hecke ζ V hV hz K).space →ₗ[ℂ] ℂ :=
  heckeIntegral hV ζ hz K ((L b.1).stronglyRegular b.2) ((L b.1).measure b.2)

theorem ordinary_independent : LinearIndependent ℂ (ordinary hV hz K L) := by
  let c (b : Label ζ V) := (L b.1).component b.2
  let d (b : Label ζ V) : RegularArgument W V (c b) := ((L b.1).argument b.2).2
  refine RegularArgument.independent (hV := hV) (ζ := ζ) hz K c d ?_ ?_
  · exact fun b => b.1.regular _ b.2.property _ ((L b.1).point_mem b.2)
  · intro a b h hm
    apply h
    apply label_injective
    have hb : (⟨(L a.1).component a.2,((L a.1).point a.2).val⟩ : M.Points V) ∈ b.2.val.val := by
      rw [← (L b.1).represents]; exact hm
    exact Subtype.ext ((W.orbit_eq_of_point hb).symm.trans ((L a.1).represents a.2))

/-- A finite measured sum at each regular stable class, with nonzero weights
allowed separately on the ordinary classes. -/
def weighted (r : Label ζ V → ℂˣ) (δ : ζ.RegularStableClass V) :
    (hecke ζ V hV hz K).space →ₗ[ℂ] ℂ :=
  ∑ c : ↥δ.orbits, (r ⟨δ,c⟩ : ℂ) • ordinary hV hz K L ⟨δ,c⟩

theorem weighted_one (δ : ζ.RegularStableClass V) : weighted hV hz K L 1 δ =
    RegularArgument.expand ζ hV hz K (L δ).row := by
  apply LinearMap.ext
  intro f
  rw [expand_row,weighted,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by simp only [Pi.one_apply,Units.val_one,one_smul]; rfl

theorem weighted_independent (r : Label ζ V → ℂˣ) : LinearIndependent ℂ (weighted hV hz K L r) := by
  apply linearIndependent_iff'.mpr
  intro s t ht α ha
  have h : ∑ b ∈ s.sigma (fun δ => (Finset.univ : Finset ↥δ.orbits)),
      (t b.1 * (r b : ℂ)) • ordinary hV hz K L b = 0 := by
    rw [Finset.sum_sigma]
    simpa only [weighted,Finset.smul_sum,smul_smul] using ht
  obtain ⟨c,hc⟩ := α.nonempty
  have e := linearIndependent_iff'.mp (ordinary_independent hV hz K L) _ _ h ⟨α,⟨c,hc⟩⟩
    (Finset.mem_sigma.mpr ⟨ha,Finset.mem_univ _⟩)
  exact (mul_eq_zero.mp e).resolve_right (r _).ne_zero

theorem row_independent :
    LinearIndependent ℂ (fun δ => RegularArgument.expand ζ hV hz K (L δ).row) := by
  simpa only [funext (weighted_one hV hz K L)] using weighted_independent hV hz K L 1

/-- Even allowing combinations across stable classes, a new weighting at
one class belongs to the old span exactly for a common change of scale. -/
theorem weighted_mem_span_iff (r s : Label ζ V → ℂˣ) (δ : ζ.RegularStableClass V) :
    weighted hV hz K L r δ ∈ Submodule.span ℂ (Set.range (weighted hV hz K L s)) ↔
      ∃ a : ℂˣ, ∀ c : ↥δ.orbits, r ⟨δ,c⟩ = a * s ⟨δ,c⟩ := by
  constructor
  · let d := ordinary hV hz K L
    let T := Finsupp.linearCombination ℂ d
    obtain ⟨g,hg⟩ := T.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (ordinary_independent hV hz K L))
    have hg' (b : Label ζ V) : g (ordinary hV hz K L b) = Finsupp.single b 1 := by
      have h := LinearMap.congr_fun hg (Finsupp.single b 1)
      simpa only [LinearMap.comp_apply,T,Finsupp.linearCombination_single,one_smul,LinearMap.id_apply] using h
    have same (t : Label ζ V → ℂˣ) (c : ↥δ.orbits) :
        g (weighted hV hz K L t δ) ⟨δ,c⟩ = (t ⟨δ,c⟩ : ℂ) := by
      simp only [weighted,map_sum,map_smul,hg',Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single c]
      · simp
      · exact fun i _ h => by simp [h]
      · simp
    intro hm
    have hp : ∃ a : ℂ, ∀ c : ↥δ.orbits,
        g (weighted hV hz K L r δ) ⟨δ,c⟩ = a * (s ⟨δ,c⟩ : ℂ) := by
      generalize weighted hV hz K L r δ = f at hm ⊢
      induction hm using Submodule.span_induction with
      | mem f h =>
        obtain ⟨ε,rfl⟩ := h
        by_cases he : ε = δ
        · subst ε; exact ⟨1,fun c => by rw [same,one_mul]⟩
        · refine ⟨0,fun c => ?_⟩
          simp [weighted,hg',Finsupp.finsetSum_apply,he]
      | zero => exact ⟨0,by simp⟩
      | add _ _ _ _ h k =>
        obtain ⟨a,ha⟩ := h
        obtain ⟨b,hb⟩ := k
        exact ⟨a+b,fun c => by rw [map_add,Finsupp.add_apply,ha,hb,add_mul]⟩
      | smul z _ _ h =>
        obtain ⟨a,ha⟩ := h
        exact ⟨z*a,fun c => by rw [map_smul,Finsupp.smul_apply,ha,smul_eq_mul,mul_assoc]⟩
    obtain ⟨a,ha⟩ := hp
    simp only [same] at ha
    obtain ⟨b,hb⟩ := δ.nonempty
    have hn : a ≠ 0 := fun h => (r ⟨δ,⟨b,hb⟩⟩).ne_zero
      ((ha ⟨b,hb⟩).trans (by rw [h,zero_mul]))
    exact ⟨Units.mk0 a hn,fun c => Units.ext (ha c)⟩
  · rintro ⟨a,ha⟩
    have he : weighted hV hz K L r δ = (a : ℂ) • weighted hV hz K L s δ := by
      simp only [weighted,ha,Units.val_mul,Finset.smul_sum,smul_smul]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self δ))

end Langlands.Stabilization.Geometric.DistributionBasis.RegularLifts
