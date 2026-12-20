import Langlands.Covering.KazhdanPatterson.KPEllipticTraceDirections
import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.BaseChange.CyclicInductionRegularDensity

/-! # Small compact characters attached to elliptic elements -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
namespace Langlands.KazhdanPatterson
open GeneralLinear JacquetLanglands AffineGeneric Filter _root_.Topology ValuativeRel HarmonicAnalysis
open scoped Classical
namespace EllipticTrace
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
local notation "G" => GeneralLinear (m+1) F
local notation "Mat₀" => Matrix (Fin (m+1)) (Fin (m+1)) F
local notation "R" => {X : Mat₀ | IsIwahoriRadical X}

private theorem radical_nhds : R ∈ 𝓝 (0 : Mat₀) := by
  have h : {z : F | valuation F z < 1} ∈ 𝓝 (0 : F) :=
    (IsValuativeTopology.mem_nhds_zero_iff _).mpr ⟨1, fun z hz => by simpa using hz⟩
  have ht : ∀ᶠ X : Mat₀ in 𝓝 0, ∀ i j, valuation F (X i j) < 1 := by
    simp only [Filter.eventually_all]
    intro i j
    have hc : Continuous (fun X : Mat₀ => X i j) := by fun_prop
    exact hc.continuousAt (x := 0) h
  exact ht.mono fun _ hx i j => ⟨(hx i j).le,fun _ => hx i j⟩

private theorem radical_compact : IsCompact R := by
  let f := fun g : G => g.val - 1
  have he : R = f '' (iwahoriRadical (F := F) m : Set G) := by
    ext X
    constructor
    · intro hX
      obtain ⟨g,hg,he⟩ := exists_mem_iwahoriRadical_coe_eq hX
      exact ⟨g,hg,by simp [f,he]⟩
    · rintro ⟨g,hg,rfl⟩
      exact hg.1
  rw [he]
  exact isCompact_iwahoriRadical.image (by unfold f; fun_prop)

private theorem nonzero_near {P : F → Prop} (hU : ∀ᶠ t in 𝓝 (0 : F), P t) : ∃ t, P t ∧ t ≠ 0 := by
  obtain ⟨γ, hγ, hγU⟩ := (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mp (show {t | P t} ∈ 𝓝 (0 : F) from hU)
  obtain ⟨a, rfl⟩ := ValuativeRel.valuation_surjective γ
  obtain ⟨r, hr0, hr1⟩ := Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation F)
  have ha : a ≠ 0 := by simpa using hγ
  have hr : r ≠ 0 := by simpa using hr0
  refine ⟨a * r, hγU ?_, mul_ne_zero ha hr⟩
  change ValuativeRel.valuation F (a * r) < ValuativeRel.valuation F a
  rw [map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.mpr hγ) hr1

private theorem small_smul {U : Set Mat₀} (hU : U ∈ 𝓝 0) :
    ∀ᶠ t : F in 𝓝 0, ∀ X ∈ R, t • X ∈ U := by
  have ht : {p : F × Mat₀ | p.1 • p.2 ∈ U} ∈ (𝓝 (0 : F)) ×ˢ 𝓝ˢ R := by
    apply radical_compact.mem_prod_nhdsSet_of_forall
    intro X _
    rw [← nhds_prod_eq]
    exact (continuous_fst.smul continuous_snd).continuousAt (x := (0,X)) (by simpa using hU)
  obtain ⟨V,hV,A,hA,hs⟩ := mem_prod_iff.mp ht
  exact Filter.eventually_of_mem hV fun t ht X hX => hs (Set.mk_mem_prod ht (subset_of_mem_nhdsSet hA hX))

private def scaledDifference (t : F) (g : G) : Mat₀ := t⁻¹ • (g.val-1)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coord_mul (t : F) (g h : G) :
    scaledDifference t (g*h) = scaledDifference t g + scaledDifference t h + scaledDifference t g * (h.val-1) := by
  unfold scaledDifference
  rw [smul_mul_assoc,← smul_add,← smul_add,Units.val_mul]
  congr 1
  noncomm_ring

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coord_mem {t : F} (ht : t ≠ 0) (hs : ∀ X ∈ R, t • X ∈ R)
    {g : G} (hg : scaledDifference t g ∈ R) : g ∈ iwahoriRadical m := by
  have hh := hs _ hg
  rw [scaledDifference,smul_inv_smul₀ ht] at hh
  obtain ⟨u,hu,he⟩ := exists_mem_iwahoriRadical_coe_eq hh
  rwa [show g = u from Units.ext (by rw [he,add_sub_cancel])]

private def smallGroup (t : F) (ht : t ≠ 0) (hs : ∀ X ∈ R, t • X ∈ R) : Subgroup G where
  carrier := {g | scaledDifference t g ∈ R}
  one_mem' := by simpa [scaledDifference] using (isIwahoriRadical_zero (F := F) (m := m))
  mul_mem' := by
    intro g h hg hh
    change IsIwahoriRadical (scaledDifference t g) at hg
    change IsIwahoriRadical (scaledDifference t h) at hh
    change IsIwahoriRadical (scaledDifference t (g*h))
    rw [coord_mul]
    exact (hg.add hh).add (hg.isIwahoriOrder.mul_radical (coord_mem ht hs hh).1)
  inv_mem' := by
    intro g hg
    change IsIwahoriRadical (scaledDifference t g) at hg
    change IsIwahoriRadical (scaledDifference t g⁻¹)
    have he : scaledDifference t g⁻¹ = -(scaledDifference t g * ((g⁻¹).val-1)) + -(scaledDifference t g) := by
      have h := coord_mul t g g⁻¹
      rw [mul_inv_cancel,show scaledDifference t (1 : G) = 0 by simp [scaledDifference]] at h
      rw [← sub_eq_zero]
      rw [h]
      abel
    rw [he]
    exact (hg.isIwahoriOrder.mul_radical (coord_mem ht hs hg).2).neg.add hg.neg

private theorem character_choice (n : ℕ) (hn : (n : F) ≠ 0) (z : F) (hz : z ≠ 0) :
    ∃ ψ : AddChar F ℂ, IsLocallyConstant ψ ∧ ψ z ^ n ≠ 1 := by
  have : NonarchimedeanAddGroup F := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨S,hS,hSU⟩ := (IsLinearTopology.hasBasis_open_submodule
      (ValuativeRel.valuation F).integer (M := F)).mem_iff.mp hU
    exact ⟨⟨S.toAddSubgroup,hS⟩,hSU⟩
  obtain ⟨ψ,hψ,hnψ⟩ := exists_addChar_continuous_ne_one F
  obtain ⟨v,hv⟩ : ∃ v, ψ v ≠ 1 := by
    by_contra! h
    exact hnψ (DFunLike.ext _ _ fun v => h v)
  let a := v / ((n : F) * z)
  let χ : AddChar F ℂ := ⟨fun y => ψ (a*y),by simp,fun y w => by rw [mul_add,AddChar.map_add_eq_mul]⟩
  refine ⟨χ,isLocallyConstant_of_continuous_addChar χ (hψ.comp (continuous_const.mul continuous_id)),?_⟩
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  change ψ (v / _ * _) ≠ 1
  rwa [div_mul_cancel₀ _ (mul_ne_zero hn hz)]

end EllipticTrace
open EllipticTrace

def KPEllipticTraceCharacterStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (m n : ℕ), (n : F) ≠ 0 → ∀ q : GeneralLinear (m+1) F, IsRegularElliptic q →
    ∀ U ∈ 𝓝 (1 : GeneralLinear (m+1) F),
    ∃ (H : Subgroup (GeneralLinear (m+1) F)) (η : GeneralLinear (m+1) F → ℂ),
      IsOpen (H : Set (GeneralLinear (m+1) F)) ∧ IsCompact (H : Set (GeneralLinear (m+1) F)) ∧ H ≤ iwahoriRadical m ∧ (H : Set (GeneralLinear (m+1) F)) ⊆ U ∧
      IsLocallyConstant η ∧ η 1 = 1 ∧ (∀ g ∈ H, ∀ h ∈ H, η (g*h) = η g * η h) ∧
      (∀ g, Matrix.trace (q*g).val = Matrix.trace q.val → η g = 1) ∧
      ∀ B : BlockShape (m+1), 2 ≤ B.length → ∀ x : GeneralLinear (m+1) F,
        ∃ u ∈ B.unipotentSubgroup F, x*u*x⁻¹ ∈ H ∧ η (x*u*x⁻¹) ^ n ≠ 1

theorem kpEllipticTraceCharacter : KPEllipticTraceCharacterStatement := by
  intro F _ _ _ _ m n hn q hq U hU
  let G := GeneralLinear (m+1) F
  let M := Matrix (Fin (m+1)) (Fin (m+1)) F
  let R := {X : M | IsIwahoriRadical X}
  have hR : R ∈ 𝓝 (0 : M) := radical_nhds
  obtain ⟨z,hz,hz0⟩ := nonzero_near (kpEllipticTraceDirections F m q hq R hR)
  obtain ⟨ψ,hψ,hzψ⟩ := character_choice n hn z hz0
  let L := fun X : M => Matrix.trace (q.val * X)
  have hc : Continuous L := (continuous_const.mul continuous_id).matrix_trace
  have hsmall : {X : M | ψ (L X) = 1} ∈ 𝓝 (0 : M) := by
    exact hc.continuousAt (x := 0) (U := {z : F | ψ z = 1}) (by
      change ∀ᶠ y in 𝓝 (L 0), ψ y = 1
      simpa [L] using hψ.eventually_eq (0 : F))
  rw [(BaseChange.isEmbedding_generalLinear_val (E := F) (m+1)).isInducing.nhds_eq_comap] at hU
  obtain ⟨V,hV,hVU⟩ := Filter.mem_comap.mp hU
  have hV' : {X : M | 1+X ∈ V} ∈ 𝓝 (0 : M) :=
    (continuous_const.add continuous_id).continuousAt (by simpa using hV)
  obtain ⟨t,⟨hs,hs',hv⟩,ht⟩ := nonzero_near ((small_smul hR).and ((small_smul hsmall).and (small_smul hV')))
  let H := smallGroup t ht hs
  let η := fun g : G => ψ (L (scaledDifference t g))
  have hH : H ≤ iwahoriRadical m := fun _ hg => coord_mem ht hs hg
  have hcoord : Continuous (scaledDifference (m := m) t) := by unfold scaledDifference; fun_prop
  have ho : IsOpen (H : Set G) := by
    refine Subgroup.isOpen_of_mem_nhds H (g := 1) ?_
    exact hcoord.continuousAt (x := 1) (U := R) (by simpa [scaledDifference] using hR)
  refine ⟨H,η,ho,isCompact_iwahoriRadical.of_isClosed_subset (H.isClosed_of_isOpen ho) hH,hH,?_,
    hψ.comp_continuous (hc.comp hcoord),by simp [η,L,scaledDifference],?_,?_,?_⟩
  · intro g hg
    apply hVU
    have h : 1 + t • scaledDifference t g ∈ V := hv _ hg
    simpa [scaledDifference,smul_inv_smul₀ ht] using h
  · intro g hg u hu
    have hg' : IsIwahoriRadical (scaledDifference t g) := hg
    have hu' : IsIwahoriRadical (scaledDifference t u) := hu
    have he : ψ (L (scaledDifference t g * (u.val-1))) = 1 := by
      have h := hs' _ (hg'.isIwahoriOrder.mul_radical hu')
      change ψ (L (t • (scaledDifference t g * scaledDifference t u))) = 1 at h
      rwa [← mul_smul_comm,show t • scaledDifference t u = u.val-1 by rw [scaledDifference,smul_inv_smul₀ ht]] at h
    unfold η
    rw [coord_mul]
    have hadd : ∀ A B : M, L (A+B) = L A + L B := fun _ _ => by simp [L,mul_add]
    rw [hadd,hadd,AddChar.map_add_eq_mul,he,mul_one,AddChar.map_add_eq_mul]
  · intro g hg
    rw [Units.val_mul] at hg
    simp [η,L,scaledDifference,mul_sub,Matrix.trace_sub,hg]
  · intro B hB x
    obtain ⟨X,hX,hL,hD⟩ := hz B hB x
    obtain ⟨u,hu,he⟩ := hD t
    have he' : scaledDifference t (x*u*x⁻¹) = X := by rw [scaledDifference,he,add_sub_cancel_left,inv_smul_smul₀ ht]
    refine ⟨u,hu,show scaledDifference t (x*u*x⁻¹) ∈ R from he'.symm ▸ hX,?_⟩
    simpa only [η,he',L,hL] using hzψ

end Langlands.KazhdanPatterson
