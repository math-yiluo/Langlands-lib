import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection
import Langlands.Covering.KazhdanPatterson.KPRankTwoNonsplitUniform

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.Nonsplit
open Filter LocalClassField GeneralLinear KTheory
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped _root_.Topology commutatorElement
attribute [local instance] trivialCoefficientAction
open HarmonicAnalysis
open HarmonicAnalysis.Distribution

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def shift (a : E) (f : SchwartzBruhat E) : SchwartzBruhat E :=
  Hecke.TestFunction.pullback (conjugationHomeomorph a⁻¹) f

theorem shift_apply (a : E) (f : SchwartzBruhat E) (y : E) : shift a f y = f (a⁻¹ * y * a) := by
  simp [shift,Hecke.TestFunction.pullback_apply]

variable [T2Space E]

def cut {V : Set E} (hv : IsClopen V) (f : SchwartzBruhat E) : SchwartzBruhat E := by
  refine ⟨V.indicator (f : E → ℂ),?_,?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    by_cases hx : x ∈ V
    · filter_upwards [hv.isOpen.mem_nhds hx,f.locallyConstant.eventually_eq x] with y hy he
      rw [Set.indicator_of_mem hy,Set.indicator_of_mem hx,he]
    · filter_upwards [hv.compl.isOpen.mem_nhds hx] with y hy
      rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hx]
  · exact HasCompactSupport.of_support_subset_isCompact (compact_support f)
      (by intro x hx; exact fun h => hx (Set.indicator_apply_eq_zero.mpr fun _ => h))

omit [T2Space E] in
theorem cut_in {V : Set E} (hv : IsClopen V) (f : SchwartzBruhat E) {x : E} (hx : x ∈ V) :
    cut hv f x = f x := Set.indicator_of_mem hx _

omit [T2Space E] in
theorem cut_out {V : Set E} (hv : IsClopen V) (f : SchwartzBruhat E) {x : E} (hx : x ∉ V) :
    cut hv f x = 0 := Set.indicator_of_notMem hx _
end
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {n : ℕ} [NeZero n]
local notation "P" => F × Fˣ
local notation "GL" => GeneralLinear 2 F
local notation "A" => rootsOfUnity n F
local notation "Mat" => Matrix (Fin 2) (Fin 2) F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem projected_test (hζ : (primitiveRoots n F).Nonempty) (σ : CentralTwoCocycle GL A)
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    (ε : FaithfulCoefficientCharacter A) (ft : SchwartzBruhat σ.Extension) :
    ∃ f : SchwartzBruhat σ.Extension, IsAntiGenuine (inl σ) ε.val f ∧
      (f : σ.Extension → ℂ) = fun y => (n : ℂ)⁻¹ * ∑ᶠ z : A, (ε.val z : ℂ) * ft (inl σ z * y) := by
  let := Fintype.ofFinite A
  obtain ⟨ζ,hζ⟩ := hζ
  refine ⟨_,isAntiGenuine_antiGenuineProjection (inl σ) ε.val ft,?_⟩
  funext y
  rw [antiGenuineProjection_apply, finsum_eq_sum_of_fintype, ← Nat.card_eq_fintype_card,
    ((mem_primitiveRoots (NeZero.pos n)).mp hζ).card_rootsOfUnity]

theorem remove_scalar (hn : (n : F) ≠ 0) (he : Even n) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* A) (hH : H = (hilbertNormResiduePairing hζ)⁻¹)
    (σ : CentralTwoCocycle GL A) [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    (ht : ∀ t u : Fin 2 → Fˣ, σ (Iwasawa.diagonalUnits t,Iwasawa.diagonalUnits u) = torusPairing H 0 t u)
    (ε : FaithfulCoefficientCharacter A) (f : SchwartzBruhat σ.Extension)
    (hf : IsAntiGenuine (inl σ) ε.val f) {p : F × F} (hd : ¬ IsSquare p.2) :
    ∃ g : SchwartzBruhat σ.Extension,
      (∀ y, projection σ y = scalar (unit p.2 ^ (n/2)) → g y = 0) ∧
      ∀ L : SchwartzBruhat σ.Extension →ₗ[ℂ] ℂ, (∀ a h, L (shift a h) = L h) → L g = L f := by
  let d := unit p.2
  obtain ⟨v,hv⟩ := exists_hilbertSymbol_eq_neg_one (a := d) (by
    change ¬ IsSquare (unit p.2 : F)
    rwa [unit_val (nonsq_ne hd)])
  let a := sectionMap σ (rep (0,v⁻¹))
  let b : A := kpSignRootOfUnity he (-1)
  let c : ℂ := ↑((ε.val b)⁻¹)
  have hc : c - 1 ≠ 0 := by
    intro hh
    have hb : (ε.val b)⁻¹ = 1 := Units.ext (sub_eq_zero.mp hh)
    have hb' : b = 1 := ε.property ((inv_eq_one.mp hb).trans (map_one ε.val).symm)
    have hu := congrArg (fun z : A => (↑z.val : F)) hb'
    have hne : (-1 : F) ≠ 1 := by norm_num
    exact hne (by simpa [b,kpSignRootOfUnity] using hu)
  refine ⟨(c-1)⁻¹ • (c • f - shift a f),?_,?_⟩
  · intro y hy
    have heq : a⁻¹ * y * a = inl σ b * y := by
      rw [scalar_action hn he hζ H hH σ ht d y a hy]
      simp only [a,NormalizedTwoCocycle.Extension.projection_sectionMap,det_rep,inv_inv,hv,b]
    change (c-1)⁻¹ * (c * f y - shift a f y) = 0
    rw [shift_apply,heq,hf]
    change (c-1)⁻¹ * (c * f y - c * f y) = 0
    rw [sub_self,mul_zero]
  · intro L hL
    rw [map_smul,map_sub,map_smul,hL,smul_eq_mul,smul_eq_mul]
    field_simp

section
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

def flipGL (F : Type) [Field F] : GeneralLinear 2 F := asGL !![0,1;1,0]

omit [CharZero F] in
theorem lower_flip (x : GL) : ((flipGL F)⁻¹ * x * flipGL F).val 1 0 = x.val 0 1 := by
  have hw : (flipGL F).val = (!![0,1;1,0] : Mat) := val_asGL (by simp [Matrix.det_fin_two])
  have he : (flipGL F)⁻¹ = flipGL F := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    rw [Units.val_mul,hw,Units.val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  rw [he,Units.val_mul,Units.val_mul,hw]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem scalar_of_diag {x : GL} {a : Fˣ} (hp : kpRankTwoParameters x = kpRankTwoParameters (scalar a))
    (hu : x.val 0 1 = 0) (hl : x.val 1 0 = 0) : x = scalar a := by
  have he : kpRankTwoParameters (scalar a) = (a.val,0) := by
    change ((Matrix.scalar (Fin 2) a.val).trace / 2,
      ((Matrix.scalar (Fin 2) a.val).trace / 2)^2 - (Matrix.scalar (Fin 2) a.val).det) = _
    simp [Matrix.scalar_apply]
  obtain ⟨h1,h2⟩ := entry_eq x (hp.trans he)
  simp [hu,eq_comm (a := (0 : F)),sub_eq_zero] at h2
  simp [h2,two_mul] at h1
  apply Units.ext
  change x.val = Matrix.scalar _ a.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hu,hl,h1,h2,Matrix.scalar_apply]
end

omit [NeZero n] in
theorem upper_test (σ : CentralTwoCocycle GL A) [TopologicalSpace σ.Extension]
    [IsTopologicalGroup σ.Extension] [T2Space σ.Extension] (hπ : Continuous (projection σ))
    (f : SchwartzBruhat σ.Extension) {a : Fˣ} (hf : ∀ y, projection σ y = scalar a → f y = 0) :
    ∃ g : SchwartzBruhat σ.Extension, (∀ y, g y ≠ 0 → (projection σ y).val 0 1 ≠ 0) ∧
      ∀ᶠ r in 𝓝 (kpRankTwoParameters (scalar a)), ∀ L : SchwartzBruhat σ.Extension →ₗ[ℂ] ℂ,
        (∀ b h, L (shift b h) = L h) →
        (∀ h k : SchwartzBruhat σ.Extension, (∀ y, kpRankTwoParameters (projection σ y) = r →
          h y = k y) → L h = L k) → L g = L f := by
  let π := projection σ
  let u (y : σ.Extension) := (π y).val 0 1
  let w (y : σ.Extension) := (π y).val 1 0
  let t (y : σ.Extension) := kpRankTwoParameters (π y)
  have hu : Continuous u := by unfold u π; fun_prop
  have hw : Continuous w := by unfold w π; fun_prop
  have ht : Continuous t := continuous_param.comp hπ
  let S := Function.support (f : σ.Extension → ℂ) ∩ {y | w y = 0}
  have hc : IsCompact ((fun y => (t y,u y)) '' S) :=
    ((compact_support f).inter_right (isClosed_eq hw continuous_const)).image (ht.prodMk hu)
  have hn : (kpRankTwoParameters (scalar a), (0 : F)) ∉ (fun y => (t y,u y)) '' S := by
    rintro ⟨y,⟨hy,hl⟩,he⟩
    exact hy (hf _ (scalar_of_diag (congrArg Prod.fst he) (congrArg Prod.snd he) hl))
  have h := hc.isClosed.isOpen_compl.mem_nhds hn
  rw [nhds_prod_eq] at h
  obtain ⟨U,hU,B,hB,hsub⟩ := mem_prod_iff.mp h
  obtain ⟨V,hV,-,hp,hVU⟩ := window hU
  obtain ⟨W,hW,-,hz,hWB⟩ := window hB
  have h₁ := (hW.preimage hu).compl
  have h₂ := (hV.preimage ht).inter (hW.preimage hu)
  let b := sectionMap σ (flipGL F)
  refine ⟨cut h₁ f + shift b (cut h₂ f),?_,?_⟩
  · intro y hy he
    apply hy
    change cut h₁ f y + shift b (cut h₂ f) y = 0
    rw [cut_out h₁ f (show y ∉ (u ⁻¹' W)ᶜ from fun h => h (show u y ∈ W from (show u y = 0 from he).symm ▸ hz)),
      zero_add,shift_apply]
    let x := b⁻¹ * y * b
    by_cases hx : x ∈ (t ⁻¹' V) ∩ (u ⁻¹' W)
    · rw [cut_in h₂ f hx]
      by_contra hne
      have hl : w x = 0 := by
        simp only [w,x,π,b,map_mul,map_inv,NormalizedTwoCocycle.Extension.projection_sectionMap,
          lower_flip,he]
      exact hsub (show (t x,u x) ∈ U ×ˢ B from ⟨hVU hx.1,hWB hx.2⟩) ⟨x,⟨hne,hl⟩,rfl⟩
    · exact cut_out h₂ f hx
  · filter_upwards [hV.isOpen.mem_nhds hp] with r hr
    intro L hL he
    rw [map_add,hL,← map_add]
    apply he
    intro y hy
    have ht' : t y ∈ V := (show t y = r from hy).symm ▸ hr
    change cut h₁ f y + cut h₂ f y = f y
    by_cases hu' : u y ∈ W
    · rw [cut_out h₁ f (fun h => h hu'),cut_in h₂ f ⟨ht',hu'⟩,zero_add]
    · rw [cut_in h₁ f hu',cut_out h₂ f (fun h => hu' h.2),add_zero]

end Langlands.KazhdanPatterson.Nonsplit
