import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts
import Langlands.Analysis.FundamentalDomainConstantTermInvariance
import Langlands.Covering.GenuineBlockConstantTerm
import Langlands.Covering.KazhdanPatterson.KPTwoBlockRadicalAdelicLift
import Langlands.Global.AdelicConstantTermAverage
import Langlands.Global.RankinSelberg.DualExpansionRectMeasure
import Langlands.Representation.Aubert.CutTransitionMaps

/-! # Integrals of lifted block averages on a rational parabolic domain -/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology NumberField
open scoped ENNReal Pointwise

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.Analysis.FibreAverage
open Langlands.GeneralLinear Langlands.Global Langlands.Automorphic
open Langlands.Global.RankinSelbergGlobal (rectangleMeasure)
open Langlands.Global.RankinSelbergGlobal.Unfolding
open Langlands.ProductLeviChamber

section Fibre

variable {H V : Type*} [Group H] [Group V] [MeasurableSpace H] [MeasurableSpace V]
  [MeasurableMul₂ H] [MeasurableMul₂ V] [MeasurableInv H] [MeasurableInv V]
  (μ : Measure H) [μ.IsMulLeftInvariant] [SFinite μ] (Λ : Subgroup H) [Countable Λ]
  {D : Set H} (hDm : MeasurableSet D) (hD : ∀ x : H, ∃! l : Λ, (l : H) * x ∈ D)
  (j : V →* H) (hj : Measurable j) (hji : Injective j)
  (Γ : Subgroup V) (hΓ : ∀ v ∈ Γ, j v ∈ Λ)
  (c : Λ → V → V) (hc : ∀ l v, j (c l v) = l * j v * (l : H)⁻¹)
  (hcΓ : ∀ (l : Λ) (v : V), v ∈ Γ → c l v ∈ Γ)
  (ν : Measure V) [ν.IsMulLeftInvariant] [ν.IsInvInvariant] [SFinite ν]
  (hcν : ∀ l, MeasurePreserving (c l) ν ν)
  {C : Set V} (hCm : MeasurableSet C) (hC : IsFundamentalDomain Γ C ν) (hC1 : ν C = 1)

include hDm hD hj hji hΓ hc hcΓ hcν hCm hC hC1 in
/-- Apply the nonnegative fibre formula to the pushforward by the folded multiplication map. -/
private theorem blockFibreIntegral {f : H → ℂ} (hf : IntegrableOn f D μ)
    (hinv : ∀ l : Λ, ∀ g, f (l * g) = f g) :
    IntegrableOn (fun g => ∫ v in C, f (j v * g) ∂ν) D μ ∧
      ∫ g in D, (∫ v in C, f (j v * g) ∂ν) ∂μ = ∫ g in D, f g ∂μ := by
  let times (x : H × V) := j x.2 * x.1
  let foldTimes := fold Λ hD ∘ times
  have htimes : Measurable times := (hj.comp measurable_snd).mul measurable_fst
  have hfoldTimes : Measurable foldTimes := (measurable_fold Λ hD hDm).comp htimes
  have hp : MeasurePreserving foldTimes ((μ.restrict D).prod (ν.restrict C)) (μ.restrict D) := by
    refine ⟨hfoldTimes, Measure.ext_of_lintegral _ fun F hF => ?_⟩
    rw [lintegral_map hF hfoldTimes]
    change (∫⁻ x, (F ∘ foldTimes) x ∂(μ.restrict D).prod (ν.restrict C)) = _
    rw [lintegral_prod _ (hF.comp hfoldTimes).aemeasurable]
    have heq := setLIntegral_fibreAverage μ Λ D hDm hD j hj hji Γ hΓ c hc hcΓ ν hcν C hCm hC
      (hF.comp (measurable_fold Λ hD hDm)) (fun l g => congrArg F (fold_mul_left Λ hD l g))
    change (∫⁻ g in D, ∫⁻ v in C, (F ∘ fold Λ hD) (j v * g) ∂ν ∂μ) = _
    rw [heq, hC1, one_mul]
    exact setLIntegral_congr_fun hDm (fun g hg => congrArg F (fold_of_mem Λ hD hg))
  have heq (x : H × V) : f (foldTimes x) = f (times x) := hinv _ _
  have hprod : Integrable (f ∘ times) ((μ.restrict D).prod (ν.restrict C)) :=
    (hp.integrable_comp_of_integrable hf).congr (Eventually.of_forall heq)
  refine ⟨hprod.integral_prod_left, ?_⟩
  change (∫ g in D, ∫ v in C, (f ∘ times) (g, v) ∂ν ∂μ) = _
  rw [← integral_prod _ hprod]
  calc
    ∫ x, (f ∘ times) x ∂(μ.restrict D).prod (ν.restrict C) =
        ∫ x, (f ∘ foldTimes) x ∂(μ.restrict D).prod (ν.restrict C) :=
      integral_congr_ae (Eventually.of_forall fun x => (heq x).symm)
    _ = ∫ g in D, f g ∂μ := by
      have hm : AEStronglyMeasurable f
          (Measure.map foldTimes ((μ.restrict D).prod (ν.restrict C))) := by
        rw [hp.map_eq]
        exact hf.aestronglyMeasurable
      change (∫ x, f (foldTimes x) ∂(μ.restrict D).prod (ν.restrict C)) = _
      rw [← integral_map hfoldTimes.aemeasurable hm, hp.map_eq]

end Fibre

section Coordinates

variable {r a b : ℕ} (h : a + b = r) (ha : 0 < a) (har : a < r)

private def upperRight {R : Type*} [CommRing R] (g : GeneralLinear r R) : Matrix (Fin a) (Fin b) R :=
  let e := finSumFinEquiv.trans (finCongr h)
  Matrix.of fun i j => g (e (Sum.inl i)) (e (Sum.inr j))

@[simp] private theorem upperRight_blockUnipotent {R : Type*} [CommRing R]
    (Y : Matrix (Fin a) (Fin b) R) : upperRight h (blockUnipotent h Y) = Y := by
  ext i j
  simp [upperRight, blockUnipotent_val, Matrix.reindex_apply]

local notation "B₂" => twoBlock r a ha har

private theorem cuts_twoBlock_eq (i : Fin (r - 1)) (hi : (i : ℕ) + 1 = a) : (B₂).cuts = {i} := by
  have hcard : (B₂).cuts.card = 1 := (B₂).cuts_card
  symm
  apply Finset.eq_of_subset_of_card_le _ (by simp [hcard])
  rw [Finset.singleton_subset_iff]
  by_contra hn
  let l : Fin (B₂).length := ⟨0, by change 0 < 2; decide⟩
  let m : Fin (B₂).length := ⟨1, by change 1 < 2; decide⟩
  let x : Fin ((B₂).size l) := ⟨i.val, by change i.val < a; omega⟩
  let y : Fin ((B₂).size m) := ⟨0, by change 0 < r - a; omega⟩
  have hx : ((B₂).index l x : ℕ) = i.val := by rw [twoBlock_index_val]; simp [l, x]
  have hy : ((B₂).index m y : ℕ) = i.val + 1 := by rw [twoBlock_index_val]; simp [m, y, hi]
  have he := (Geometric.blockIndex_eq_iff_cut_sides B₂ ((B₂).index l x) ((B₂).index m y)).mpr
    (fun j hj => by
      have hji : j.val ≠ i.val := fun he => hn (Fin.ext he ▸ hj)
      simp only [hx, hy]
      omega)
  simp [Geometric.blockIndex_index, l, m] at he

include ha har in
private theorem blockUnipotent_mem_of_cut {R : Type*} [CommRing R] {P : BlockShape r}
    {i : Fin (r - 1)} (hi : i ∈ P.cuts) (hia : i.val + 1 = a) (Y : Matrix (Fin a) (Fin b) R) :
    blockUnipotent h Y ∈ P.unipotentSubgroup R :=
  Aubert.unipotentSubgroup_le_of_cuts_subset
    (show (B₂).cuts ⊆ P.cuts by rw [cuts_twoBlock_eq ha har i hia, Finset.singleton_subset_iff]; exact hi)
    (blockUnipotent_mem_unipotentSubgroup_twoBlock ha har h Y)

private theorem conj_mem_twoBlockRadical {R : Type*} [CommRing R] {g : GeneralLinear r R}
    (hg : g ∈ (B₂).parabolic R) {v : GeneralLinear r R} (hv : v ∈ (B₂).unipotentSubgroup R) :
    g * v * g⁻¹ ∈ (B₂).unipotentSubgroup R := by
  obtain ⟨u, hu, rfl⟩ := hv
  let G : (B₂).parabolic R := ⟨g, hg⟩
  exact ⟨G * u * G⁻¹, Subgroup.Normal.conj_mem inferInstance u hu G, rfl⟩

private def radicalConj {R : Type*} [CommRing R] (g : (B₂).parabolic R) :
    Multiplicative (Matrix (Fin a) (Fin b) R) →*
      Multiplicative (Matrix (Fin a) (Fin b) R) := by
  let f := fun X : Multiplicative (Matrix (Fin a) (Fin b) R) =>
    Multiplicative.ofAdd (upperRight h (g.val * blockUnipotent h X.toAdd * g.val⁻¹))
  have hf (X) : blockUnipotent h (f X).toAdd = g.val * blockUnipotent h X.toAdd * g.val⁻¹ := by
    obtain ⟨Y, hY⟩ := exists_blockUnipotent_eq_of_mem_unipotentSubgroup_twoBlock ha har h
      (conj_mem_twoBlockRadical ha har g.property
        (blockUnipotent_mem_unipotentSubgroup_twoBlock ha har h X.toAdd))
    simp [f, ← hY]
  refine { toFun := f, map_one' := ?_, map_mul' := ?_ }
  · apply Multiplicative.toAdd.injective
    apply Langlands.KazhdanPatterson.blockUnipotent_injective h
    rw [hf]
    simp [blockUnipotent_zero]
  · intro X Y
    apply Multiplicative.toAdd.injective
    apply Langlands.KazhdanPatterson.blockUnipotent_injective h
    simp only [hf, toAdd_mul, blockUnipotent_add]
    group

private theorem blockUnipotent_radicalConj {R : Type*} [CommRing R] (g : (B₂).parabolic R)
    (X : Multiplicative (Matrix (Fin a) (Fin b) R)) :
    blockUnipotent h (radicalConj h ha har g X).toAdd =
      g.val * blockUnipotent h X.toAdd * g.val⁻¹ := by
  obtain ⟨Y, hY⟩ := exists_blockUnipotent_eq_of_mem_unipotentSubgroup_twoBlock ha har h
    (conj_mem_twoBlockRadical ha har g.property
      (blockUnipotent_mem_unipotentSubgroup_twoBlock ha har h X.toAdd))
  change blockUnipotent h (upperRight h (g.val * blockUnipotent h X.toAdd * g.val⁻¹)) = _
  rw [← hY, upperRight_blockUnipotent (R := R)]

private theorem radicalConj_inv {R : Type*} [CommRing R] (g : (B₂).parabolic R)
    (X : Multiplicative (Matrix (Fin a) (Fin b) R)) :
    radicalConj h ha har g⁻¹ (radicalConj h ha har g X) = X := by
  apply Multiplicative.toAdd.injective
  apply Langlands.KazhdanPatterson.blockUnipotent_injective h
  simp only [blockUnipotent_radicalConj, Subgroup.coe_inv, inv_inv]
  group

private theorem continuous_radicalConj {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (g : (B₂).parabolic R) : Continuous (radicalConj h ha har g) := by
  apply continuous_ofAdd.comp
  have hg : Continuous fun x : Multiplicative (Matrix (Fin a) (Fin b) R) =>
      g.val * blockUnipotent h x.toAdd * g.val⁻¹ :=
    (continuous_const.mul ((continuous_blockUnipotent h).comp continuous_toAdd)).mul
      continuous_const
  exact continuous_matrix fun i j => (Units.continuous_val.comp hg).matrix_elem
    ((finSumFinEquiv.trans (finCongr h)) (Sum.inl i))
    ((finSumFinEquiv.trans (finCongr h)) (Sum.inr j))

private def radicalConjEquiv {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (g : (B₂).parabolic R) : Multiplicative (Matrix (Fin a) (Fin b) R) ≃ₜ*
      Multiplicative (Matrix (Fin a) (Fin b) R) where
  toFun := radicalConj h ha har g
  invFun := radicalConj h ha har g⁻¹
  left_inv := radicalConj_inv h ha har g
  right_inv := fun X => by simpa only [inv_inv] using radicalConj_inv h ha har g⁻¹ X
  map_mul' := map_mul (radicalConj h ha har g)
  continuous_toFun := continuous_radicalConj h ha har g
  continuous_invFun := continuous_radicalConj h ha har g⁻¹

end Coordinates

section Adelic

universe u v
variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace E]
  [BorelSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  (U : UnipotentLiftFamily p s) (P : BlockShape r)

local notation "Λ" => (Subgroup.map s (P.parabolic K))

private theorem constantTermIntegrand_of_periodic {a b : ℕ} {f : E → ℂ}
    {j : AdelicBlockUnipotent K a b →* E}
    (hf : ∀ (Y : Matrix (Fin a) (Fin b) K) g, f (j (Multiplicative.ofAdd (Y.map (diagonal K))) * g) = f g)
    (g : E) (Y : Matrix (Fin a) (Fin b) (Adeles K)) :
    constantTermIntegrand j f g (matrixQuotientMap Y) = f (j (Multiplicative.ofAdd Y) * g) := by
  obtain ⟨Z, hZ⟩ := exists_rational_of_matrixQuotientMap_eq
    (matrixQuotientMap_matrixLift (matrixQuotientMap Y)).symm
  rw [constantTermIntegrand, hZ, ofAdd_add, map_mul, mul_assoc, hf]

private theorem continuous_blockUnipotentAverage_of_periodic {a b : ℕ} {f : E → ℂ}
    {j : AdelicBlockUnipotent K a b →* E} (hc : Continuous j) (hfc : Continuous f)
    (hf : ∀ (Y : Matrix (Fin a) (Fin b) K) g, f (j (Multiplicative.ofAdd (Y.map (diagonal K))) * g) = f g) :
    Continuous (blockUnipotentAverage j f) := by
  let Q := Matrix (Fin a) (Fin b) (AdeleQuotient K)
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let ν := matrixQuotientHaar K a b
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (matrixQuotientHaar K a b))
  have hcont : Continuous fun x : Q × E => constantTermIntegrand j f x.2 x.1 := by
    rw [← ((isOpenQuotientMap_matrixQuotientMap (K := K) a b).prodMap
      IsOpenQuotientMap.id).continuous_comp_iff]
    have heq : (fun x : Q × E => constantTermIntegrand j f x.2 x.1) ∘
        Prod.map matrixQuotientMap id = fun x : Matrix (Fin a) (Fin b) (Adeles K) × E =>
          f (j (Multiplicative.ofAdd x.1) * x.2) :=
      funext fun x => constantTermIntegrand_of_periodic hf x.2 x.1
    rw [heq]
    exact hfc.comp (((hc.comp continuous_ofAdd).comp continuous_fst).mul continuous_snd)
  let q : C(E, C(Q, ℂ)) := ContinuousMap.curry ⟨_, hcont.comp continuous_swap⟩
  let L : C(Q, ℂ) →L[ℝ] Lp ℂ 1 ν := ContinuousMap.toLp 1 ν ℝ
  have heq (g : E) : (∫ x, L (q g) x ∂ν) = blockUnipotentAverage j f g :=
    integral_congr_ae (ContinuousMap.coeFn_toLp ν (q g))
  rw [← funext heq]
  exact continuous_integral.comp (L.continuous.comp q.continuous)

private local instance : T2Space (Adeles K) := adeles_t2Space K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance (a b : ℕ) : MeasurableSpace (AdelicBlockUnipotent K a b) := borel _
private local instance (a b : ℕ) : BorelSpace (AdelicBlockUnipotent K a b) := ⟨rfl⟩
private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (Adeles K)) := borel _
private local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (Adeles K)) := ⟨rfl⟩
private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := borel _
private local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := ⟨rfl⟩

private theorem rational_mem_twoBlock {a : ℕ} {ha : 0 < a} {har : a < r}
    (g : (twoBlock r a ha har).parabolic K) :
    AdelicGL.rational K r g.val ∈ (twoBlock r a ha har).parabolic (Adeles K) := by
  rw [BlockShape.mem_parabolic_iff] at ⊢
  intro j l x y hlj
  change diagonal K (g.val ((twoBlock r a ha har).index j x) ((twoBlock r a ha har).index l y)) = 0
  rw [(BlockShape.mem_parabolic_iff _ _ _).mp g.property j l x y hlj, map_zero]

private theorem radicalConj_rational {a b : ℕ} (h : a + b = r) {ha : 0 < a} {har : a < r}
    (g : (twoBlock r a ha har).parabolic K) (Y : Matrix (Fin a) (Fin b) K) :
    (radicalConj h ha har (⟨AdelicGL.rational K r g.val, rational_mem_twoBlock g⟩)
      (Multiplicative.ofAdd (Y.map (diagonal K)))).toAdd =
        (radicalConj h ha har g (Multiplicative.ofAdd Y)).toAdd.map (diagonal K) := by
  apply Langlands.KazhdanPatterson.blockUnipotent_injective h
  rw [← rational_blockUnipotent, blockUnipotent_radicalConj, blockUnipotent_radicalConj,
    map_mul, map_mul, map_inv, rational_blockUnipotent]
  rfl

variable {U P}

/-- A cut radical of a block shape lies in its adelic unipotent radical. -/
theorem lift_mem_unipotentSubgroup_of_cutStep {k : Fin r} (hk : IsCutStep P k)
    (X : AdelicBlockUnipotent K (r - k) k) :
    p (U.lift (Nat.sub_add_cancel k.isLt.le) X) ∈ P.unipotentSubgroup (Adeles K) := by
  obtain ⟨i, hi, he⟩ := hk
  change p (U.lift (Nat.sub_add_cancel k.isLt.le) (Multiplicative.ofAdd X.toAdd)) ∈ _
  rw [U.isUnipotentLift (Nat.sub_add_cancel k.isLt.le) X.toAdd]
  have hk₀ := k.isLt
  have hi₀ := i.isLt
  exact blockUnipotent_mem_of_cut (Nat.sub_add_cancel k.isLt.le) (by omega) (by omega) hi
    (by omega) X.toAdd

/-- Averaging along one cut preserves continuity, left rational parabolic invariance and
integration over a strict domain of the rational parabolic. -/
theorem blockUnipotentAverage_preserves_integral
    {n : ℕ} (hn : 0 < n) (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    [SecondCountableTopology E] [Countable Λ] (μ : Measure E) [μ.IsMulLeftInvariant] [SFinite μ]
    {D : Set E} (hDm : MeasurableSet D) (hD : ∀ g, ∃! l : Λ, (l : E) * g ∈ D)
    {k : Fin r} (hk : IsCutStep P k) {f : E → ℂ} (hf : Continuous f)
    (hfinv : ∀ l : Λ, ∀ g, f (l * g) = f g) (hfint : IntegrableOn f D μ) :
    let A := blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) f
    Continuous A ∧ (∀ l : Λ, ∀ g, A (l * g) = A g) ∧ IntegrableOn A D μ ∧
      (∫ g in D, A g ∂μ) = ∫ g in D, f g ∂μ := by
  obtain ⟨i, hi, hsum⟩ := hk
  let a := r - k.val
  let b := k.val
  have h : a + b = r := Nat.sub_add_cancel k.isLt.le
  have ha : 0 < a := by dsimp [a]; omega
  have har : a < r := by have := i.isLt; dsimp [a]; omega
  have hia : i.val + 1 = a := by dsimp [a]; omega
  let V := AdelicBlockUnipotent K a b
  let j := U.lift h
  let B := twoBlock r a ha har
  have hcut : B.cuts ⊆ P.cuts := by
    rw [cuts_twoBlock_eq ha har i hia, Finset.singleton_subset_iff]; exact hi
  have hjv (x : V) : p (j x) = blockUnipotent h x.toAdd := U.isUnipotentLift h x.toAdd
  have hjc : Continuous j := U.continuous_lift h
  have hji : Injective j := by
    intro x y heq
    apply Multiplicative.toAdd.injective
    apply Langlands.KazhdanPatterson.blockUnipotent_injective h
    rw [← hjv, ← hjv, heq]
  let Γ : Subgroup V := (rectLattice K a b).toSubgroup
  have hΓ (x) (hx : x ∈ Γ) : j x ∈ Λ := by
    obtain ⟨Y, hY⟩ := (mem_rectLattice_iff K a b x.toAdd).mp hx
    have heq : Multiplicative.ofAdd (Y.map (diagonal K)) = x := congrArg Multiplicative.ofAdd hY
    rw [← heq, U.lift_rational h Y]
    exact ⟨_, ((P.mem_unipotentSubgroup_iff K _).mp
      (blockUnipotent_mem_of_cut h ha har hi hia Y)).1, rfl⟩
  have hfper (X : Matrix (Fin a) (Fin b) K) (g : E) :
      f (j (Multiplicative.ofAdd (X.map (diagonal K))) * g) = f g :=
    hfinv ⟨_, hΓ _ ((mem_rectLattice_iff K a b _).mpr ⟨X, rfl⟩)⟩ g
  have hs : Injective s := fun x y he => AdelicGL.rational_injective K r (by
    rw [← U.map_rational, ← U.map_rational, he])
  let invΛ : Λ ≃* P.parabolic K := (Subgroup.equivMapOfInjective (P.parabolic K) s hs).symm
  have hsrc (l : Λ) : s (invΛ l).val = (l : E) := by
    exact congrArg Subtype.val (invΛ.symm_apply_apply l)
  let rational (l : Λ) : B.parabolic K := ⟨(invΛ l).val,
    Aubert.parabolic_le_of_cuts_subset hcut (invΛ l).property⟩
  let cj (l : Λ) : V ≃ₜ* V := radicalConjEquiv h ha har
    ⟨AdelicGL.rational K r (rational l).val, rational_mem_twoBlock (rational l)⟩
  have hcbase (l : Λ) (x : V) : p (j (cj l x)) = p (l * j x * (l : E)⁻¹) := by
    rw [hjv, map_mul, map_mul, map_inv, hjv, ← hsrc l, U.map_rational]
    exact blockUnipotent_radicalConj h ha har _ x
  have hcj (l : Λ) (x : V) : j (cj l x) = l * j x * (l : E)⁻¹ := by
    obtain ⟨y, rfl⟩ := (adelicBlockUnipotentPowerHomeomorph K a b hn).surjective x
    change j (cj l (y ^ n)) = l * j (y ^ n) * (l : E)⁻¹
    rw [map_pow, map_pow, map_pow]
    have hpoweq := Langlands.pow_eq_of_map_eq_of_central_kernel n p hcent hpow (hcbase l y)
    calc
      j (cj l y) ^ n = (l * j y * (l : E)⁻¹) ^ n := hpoweq
      _ = l * j y ^ n * (l : E)⁻¹ := (map_pow (MulAut.conj (l : E)) (j y) n).symm
  have hcΓ (l : Λ) (x : V) (hx : x ∈ Γ) : cj l x ∈ Γ := by
    obtain ⟨Y, hY⟩ := (mem_rectLattice_iff K a b x.toAdd).mp hx
    rw [← show Multiplicative.ofAdd (Y.map (diagonal K)) = x from congrArg Multiplicative.ofAdd hY]
    exact (mem_rectLattice_iff K a b _).mpr
      ⟨(radicalConj h ha har (rational l) (Multiplicative.ofAdd Y)).toAdd,
        (radicalConj_rational h (rational l) Y).symm⟩
  let ν : Measure V := rectangleMeasure K a b
  let C : Set V := rectDomain K a b
  let : Countable Γ := inferInstanceAs (Countable (rectLattice K a b))
  let : LocallyCompactSpace V := inferInstanceAs (LocallyCompactSpace (Fin a → Fin b → Adeles K))
  let : SecondCountableTopology V :=
    inferInstanceAs (SecondCountableTopology (Fin a → Fin b → Adeles K))
  let hν : (rectangleMeasure K a b).IsAddHaarMeasure := inferInstance
  let : ν.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := hν.toIsFiniteMeasureOnCompacts
      toIsMulLeftInvariant := ⟨hν.map_add_left_eq_self⟩
      toIsOpenPosMeasure := hν.toIsOpenPosMeasure }
  let : ν.IsMulRightInvariant := ⟨fun x => by
    simp only [mul_comm _ x, map_mul_left_eq_self]⟩
  let : ν.IsInvInvariant := ConstantTermAverage.isInvInvariant_of_isMulRightInvariant ν
  have hCm : MeasurableSet C := measurableSet_rectDomain K a b
  have hC : IsFundamentalDomain Γ C ν :=
    IsFundamentalDomain.mk' hCm.nullMeasurableSet (existsUnique_add_mem_rectDomain K a b)
  have hC1 : ν C = 1 := rectangleMeasure_rectDomain K a b
  have hcν (l : Λ) : MeasurePreserving (cj l) ν ν := by
    apply ConstantTermAverage.measurePreserving_of_preserves_fundamentalDomain ν (cj l) Γ ?_
      hCm hC (by rw [hC1]; exact one_ne_zero) (by rw [hC1]; exact ENNReal.one_ne_top)
    intro x
    refine ⟨hcΓ l x, fun hx => ?_⟩
    have hx' := hcΓ l⁻¹ (cj l x) hx
    rwa [cj_inv_cj' Λ j hji (fun l => cj l) hcj l x] at hx'
  have havg (g : E) : blockUnipotentAverage j f g = ∫ x in C, f (j x * g) ∂ν := by
    have hq : MeasurePreserving (fun x : V => matrixQuotientMap x.toAdd) (ν.restrict C)
        (matrixQuotientHaar K a b) :=
      ⟨((continuous_matrixQuotientMap' K a b).comp continuous_toAdd).measurable,
        map_matrixQuotientMap_restrict' K a b⟩
    have hcm : Continuous (constantTermIntegrand j f g) := by
      rw [← (isOpenQuotientMap_matrixQuotientMap (K := K) a b).continuous_comp_iff]
      exact (hf.comp ((hjc.comp continuous_ofAdd).mul continuous_const)).congr
        (fun Y => (constantTermIntegrand_of_periodic hfper g Y).symm)
    rw [blockUnipotentAverage, ← hq.map_eq,
      integral_map hq.measurable.aemeasurable hcm.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x => constantTermIntegrand_of_periodic hfper g x.toAdd)
  have hfold (g : E) : blockUnipotentAverage j f g = foldConstantTerm Λ D hD j ν C f g := by
    rw [havg, foldConstantTerm, hC1, ENNReal.toReal_one, inv_one, one_smul]
    exact integral_congr_ae (Eventually.of_forall fun x => (hfinv _ _).symm)
  refine ⟨continuous_blockUnipotentAverage_of_periodic hjc hf hfper, fun l g => ?_, ?_⟩
  · rw [hfold, hfold]
    exact foldConstantTerm_mul_left Λ D hD j hji Γ hΓ (fun l => cj l) hcj hcΓ ν hcν C hC l f g
  · change IntegrableOn (blockUnipotentAverage j f) D μ ∧
      (∫ g in D, blockUnipotentAverage j f g ∂μ) = ∫ g in D, f g ∂μ
    rw [funext havg]
    exact blockFibreIntegral μ Λ hDm hD j hjc.measurable hji Γ hΓ (fun l => cj l) hcj hcΓ ν hcν
      hCm hC hC1 hfint hfinv

end Adelic

end Langlands.Covering.GenuineAutomorphic
