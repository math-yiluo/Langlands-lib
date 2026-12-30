import Langlands.Stabilization.Global.HeckeIdentityTest
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.Global.AdelicGroupPolish
import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Langlands.Analysis.CompactManifoldVectorIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Group.Integral

/-! # Compact averaging in the infinite factor and a finite level indicator -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open CategoryTheory AlgebraicGeometry MeasureTheory Set TopologicalSpace
open scoped Classical ContDiff Manifold Pointwise
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Stabilization.Global
namespace HeckeData

section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ,E) ∞ H]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
local notation "IH" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,ℂ)

omit [LocallyCompactSpace H] in
private theorem average (K : Subgroup H) (hK : IsCompact (K : Set H)) (b : H → ℂ)
    (hb : ContMDiff IH IC ∞ b) (hc : HasCompactSupport b) :
    ∃ a : H → ℂ, ContMDiff IH IC ∞ a ∧ HasCompactSupport a ∧
      (∀ x, (∀ k ∈ K, b (k * x) = 1) → a x = 1) ∧
      (∀ k ∈ K, ∀ x, a (k * x) = a x) ∧
      ∀ y, (∀ x, b (x * y) = b x) → ∀ x, a (x * y) = a x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
  let : μ.IsHaarMeasure := by dsimp [μ]; infer_instance
  have hμ : μ univ = 1 := by
    simpa only [μ, PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts K)))
  let a (x : H) := ∫ k : K, b (k.val⁻¹ * x) ∂μ
  let j : C(K,H) := ⟨Subtype.val, continuous_subtype_val⟩
  have hd : ContMDiff ((IH).prod IH) IC ∞ (fun p : H × H => b (p.2⁻¹ * p.1)) :=
    hb.comp (contMDiff_snd.inv.mul contMDiff_fst)
  have hs := (Langlands.Analysis.compactManifoldVectorIntegral K E H E H ℂ μ
    (1 : C(K,ℂ)) j _ hd).2.1
  refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ContinuousMap.one_apply, one_smul] at hs
    exact hs
  · have hC := hK.mul (show IsCompact (tsupport b) from hc)
    apply hC.of_isClosed_subset (isClosed_tsupport a)
    apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hn
    have hz (k : K) : b (k.val⁻¹ * x) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      hn ⟨k.val, k.property, _, hm, mul_inv_cancel_left _ _⟩
    exact hx (by simp only [a, hz, integral_zero])
  · intro x h
    have ho (k : K) : b (k.val⁻¹ * x) = 1 := h _ (K.inv_mem k.property)
    simp [a, ho, integral_const, measureReal_def, hμ]
  · intro k hk x
    let y : K := ⟨k, hk⟩
    dsimp only [a]
    rw [← integral_mul_left_eq_self (μ := μ) (fun t : K => b (t.val⁻¹ * (k * x))) y]
    simp only [Subgroup.coe_mul, mul_inv_rev, y, mul_assoc, inv_mul_cancel_left]
  · intro y hy x
    simp only [a, ← mul_assoc, hy]

private theorem two_compacts [SigmaCompactSpace H] [NormalSpace H]
    (K L : Subgroup H) (hK : IsCompact (K : Set H)) (hL : IsCompact (L : Set H)) :
    ∃ a : H → ℂ, ContMDiff IH IC ∞ a ∧ HasCompactSupport a ∧ a 1 = 1 ∧
      (∀ k ∈ K, ∀ x, a (k * x) = a x) ∧ ∀ l ∈ L, ∀ x, a (x * l) = a x := by
  obtain ⟨V,hV,hsub⟩ := exists_compact_superset (hK.mul hL)
  obtain ⟨b,hb,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior IH
    (n := (⊤ : ℕ∞)) (hK.mul hL).isClosed hsub
  have hc : HasCompactSupport (fun x => (b x : ℂ)) := by
    refine hV.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hV.isClosed)
    intro x hx
    by_contra h
    exact hx (by simp [hz _ h])
  obtain ⟨f,hf,cf,fo,fk,_⟩ := average K hK (fun x => (b x : ℂ))
    (Complex.ofRealCLM.contMDiff.comp b.contMDiff) hc
  obtain ⟨g,hg,cg,go,gl,gk⟩ := average L hL (fun x => f x⁻¹)
    (hf.comp (contMDiff_inv IH ∞)) (cf.comp_homeomorph (Homeomorph.inv H))
  refine ⟨fun x => g x⁻¹, hg.comp (contMDiff_inv IH ∞), cg.comp_homeomorph (Homeomorph.inv H),
    ?_, ?_, ?_⟩
  · apply go
    intro l hl
    apply fo
    intro k hk
    have h := hb.self_of_nhdsSet (k * l⁻¹) ⟨_, hk, _, L.inv_mem hl, rfl⟩
    simp [h]
  · intro k hk x
    simp only [mul_inv_rev]
    exact gk k⁻¹ (fun z => by simp only [mul_inv_rev, inv_inv, fk k hk]) x⁻¹
  · intro l hl x
    simp only [mul_inv_rev]
    exact gl _ (L.inv_mem hl) _

end Smooth

open scoped CategoryTheory.MonObj
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
local notation "A" => AdelicGroupPoints F G
local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G

private theorem infinite_test (D : HeckeData F G) (red : IsConnectedReductive G) :
    ∃ h : Ai → ℂ, Continuous h ∧ h ∈ InfinitePlotSmoothFunctions F G ∧
      HasCompactSupport h ∧ h 1 = 1 ∧
      (∀ k ∈ D.K, ∀ x, h (k * x) = h x) ∧
      ∀ k ∈ D.K, ∀ x, h (x * infinite F G (D.θ (ofInfinite F G k))) = h x := by
  let : Smooth G.X.hom := red.smooth
  obtain ⟨d, hd⟩ := red.exists_smoothOfRelativeDimension
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hd
  let := smoothLieGroup F G hd
  let t : Ai →* Ai := (infinite F G).toMonoidHom.comp
    (D.θ.toMulEquiv.toMonoidHom.comp (ofInfinite F G).toMonoidHom)
  have ht : Continuous t := (infinite F G).continuous.comp
    (D.θ.continuous.comp (ofInfinite F G).continuous)
  obtain ⟨h,hs,hc,h1,hk,hl⟩ := two_compacts (E := smoothModel F d)
    D.K (D.K.map t) D.compact (D.compact.image ht)
  exact ⟨h, hs.continuous, (isPlotSmooth_iff_contMDiff F G hd h).2 hs, hc, h1, hk,
    fun k hk => hl (t k) ⟨k,hk,rfl⟩⟩

private theorem separated_twist (D : HeckeData F G) (sep : D.SeparatedInfinity) :
    (∀ k, finite F G (D.θ (ofInfinite F G k)) = 1) ∧
    ∀ l, infinite F G (D.θ (ofFinite F G l)) = 1 := by
  constructor
  · intro k
    have h := congrArg (finite F G) (sep.twist (ofInfinite F G k) 1)
    simpa only [mix, map_one, infinite_ofInfinite, ← ofInfinite_eq_pair, finite_ofInfinite] using h
  · intro l
    have h := congrArg (infinite F G) (sep.twist 1 (ofFinite F G l))
    simpa only [mix, map_one, finite_ofFinite, ← ofFinite_eq_pair, infinite_ofFinite] using h

end HeckeData

open scoped CategoryTheory.MonObj
open HeckeData

theorem heckeIdentityTest : HeckeIdentityTestStatement := by
  intro F _ _ G _ D red center sep U hU
  let : Smooth G.X.hom := red.smooth
  obtain ⟨h, hc, hp, hcompact, hone, hleft, hright⟩ := infinite_test D red
  obtain ⟨hfi, hif⟩ := separated_twist D sep
  let ind := (U : Set (FiniteAdelicGroupPoints F G)).indicator (fun _ => (1 : ℂ))
  have hi : Continuous ind := U.isClopen.continuous_indicator continuous_const
  have same {x y : FiniteAdelicGroupPoints F G} (hxy : x ∈ U ↔ y ∈ U) : ind x = ind y := by
    by_cases hx : x ∈ U
    · simp [ind, hx, hxy.mp hx]
    · simp [ind, hx, mt hxy.mpr hx]
  let f (x : AdelicGroupPoints F G) := h (infinite F G x) * ind (finite F G x)
  have hsm : IsAdelicSmoothFunction F G f := by
    refine ⟨(hc.comp (infinite F G).continuous).mul (hi.comp (finite F G).continuous), ?_,
      U.toSubgroup, U.isOpen, ?_⟩
    · intro b
      have he : functionInfiniteSlice F G f b = ind b • h := by
        funext a
        simp only [functionInfiniteSlice, f, infinite_pair, finite_pair, Pi.smul_apply, smul_eq_mul,
          mul_comm]
      rw [he]
      exact Submodule.smul_mem _ _ hp
    · intro l hl x
      have eq := same (show finite F G x * l ∈ U ↔ finite F G x ∈ U from
        U.mul_mem_cancel_right hl)
      simp only [f, map_mul, infinite_ofFinite, mul_one, finite_ofFinite, eq]
  have hsup : HasCompactSupport f := by
    have cu : IsCompact (U : Set (FiniteAdelicGroupPoints F G)) :=
      D.compact_finite.of_isClosed_subset U.isClopen.isClosed hU
    have hb := (split F G).toHomeomorph.isCompact_preimage.mpr (hcompact.prod cu)
    refine hb.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hb.isClosed)
    intro x hx
    obtain ⟨hi', hf'⟩ := mul_ne_zero_iff.mp (show f x ≠ 0 from hx)
    exact ⟨subset_tsupport _ hi', by
      change finite F G x ∈ U
      simpa [ind, Set.indicator] using hf'⟩
  have kinv (k : D.K) (x : AdelicGroupPoints F G) :
      f ((ofInfinite F G k.val)⁻¹ * x) = f x ∧ f (x * D.θ (ofInfinite F G k.val)) = f x := by
    simp only [f, map_mul, map_inv, infinite_ofInfinite, finite_ofInfinite, inv_one, one_mul,
      hfi, mul_one, hleft _ (D.K.inv_mem k.property), hright _ k.property, and_self]
  have hf : f ∈ D.space := by
    refine ⟨hsm, ⟨tsupport f, hsup, fun x hx => ⟨x, subset_tsupport _ hx, 1, mul_one x⟩⟩,
      ?_, ?_⟩
    · intro x z
      have hz : z = 1 := Subtype.ext (show z.val ∈ (⊥ : Subgroup (AdelicGroupPoints F G)) from
        center ▸ z.property)
      simp [hz]
    · let t := (finite F G).toMonoidHom.comp
        (D.θ.toMulEquiv.toMonoidHom.comp (ofFinite F G).toMonoidHom)
      have ht : Continuous t := (finite F G).continuous.comp
        (D.θ.continuous.comp (ofFinite F G).continuous)
      let C := Submodule.span ℂ ({1} : Set (D.K → ℂ))
      have const (z : ℂ) : (fun _ : D.K => z) ∈ C :=
        Submodule.mem_span_singleton.mpr ⟨z, by ext; simp⟩
      refine ⟨⟨C, by unfold C; infer_instance, U ⊓ U.comap t ht, inf_le_left.trans hU⟩,
        ?_, ?_, ?_, ?_⟩
      · intro x
        exact (funext fun k => (kinv k x).1).symm ▸ const (f x)
      · intro x
        exact (funext fun k => (kinv k x).2).symm ▸ const (f x)
      · intro k hk x
        have eq := same (show k * finite F G x ∈ U ↔ finite F G x ∈ U from U.mul_mem_cancel_left hk.1)
        simp only [f, map_mul, infinite_ofFinite, finite_ofFinite, one_mul, eq]
      · intro k hk x
        have eq := same (show finite F G x * finite F G (D.θ (ofFinite F G k)) ∈ U ↔
            finite F G x ∈ U from U.mul_mem_cancel_right hk.2)
        simp only [f, map_mul, hif, mul_one, eq]
  have hs : f ∈ D.symmetric (fun _ => .refl _) := by
    refine ⟨hf, fun v x y e t => congrArg f (ext_atPlace F G ?_)⟩
    intro w
    by_cases hw : w = v
    · subst w
      exact e
    · exact t w hw
  refine ⟨⟨f, hs⟩, ?_, hsup, kinv, ?_⟩
  · change f 1 = 1
    simp [f, ind, hone]
  · intro a b
    change f (pair F G a b) = if b ∈ U then f (ofInfinite F G a) else 0
    by_cases hb : b ∈ U <;> simp [f, ind, hb]

end Langlands.Stabilization.Global
