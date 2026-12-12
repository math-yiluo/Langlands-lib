import Langlands.Covering.KazhdanPatterson.KPRankTwoProductConvergence
import Langlands.Covering.KazhdanPatterson.KPRankTwoProductExchange
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingProof
import Langlands.Covering.KazhdanPatterson.KPPlaceSetReferenceIntegral
import Langlands.Covering.KazhdanPatterson.KPRestrictedUnipotentLift

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.RankTwoProduct

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear KTheory
open Langlands.Covering.GenuineAutomorphic Langlands.Automorphic
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
universe u

abbrev Root := permutationInversions 2 (Fin.revPerm : Equiv.Perm (Fin 2))⁻¹

def root : Root := ⟨(0,1), by decide⟩

scoped instance : Unique Root where
  default := root
  uniq i := by
    have hi := (Finset.mem_filter.mp i.property).2.1
    have h0 : i.val.1 = 0 := by omega
    have h1 : i.val.2 = 1 := by omega
    exact Subtype.ext (Prod.ext h0 h1)

theorem root_entry {R : Type*} [Zero R] (b : R) :
    weylInversionMatrix Fin.revPerm (fun _ : Root => b) 0 1 = b :=
  weylInversionMatrix_apply_coe Fin.revPerm (fun _ => b) root

theorem root_sum {R : Type*} [AddCommMonoid R] (b : R) :
    simpleRootEntrySum (weylInversionMatrix Fin.revPerm (fun _ : Root => b)) = b := by
  simp [simpleRootEntrySum, Fin.sum_univ_two, root_entry]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

def charFactor (ψ : AddChar (Adeles K) Circle) (v : V) (b : F v) : ℂ :=
  ((ψ (kpAdeleSingle v (-b)) : Circle) : ℂ)

theorem char_standard (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ) : Standard (charFactor ψ) := by
  apply eventually_cofinite.mpr
  refine (finite_setOf_kpAdeleSingle_ne_one ψ hψ).subset ?_
  intro v hv
  by_contra hn
  apply hv
  intro b hb
  have he : ψ (kpAdeleSingle v (-b)) = 1 := by
    by_contra hh
    exact hn ⟨_, (O v).neg_mem hb, hh⟩
  rw [charFactor, he, Circle.coe_one]

theorem tensor_char (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ) (Y : Adeles K) :
    tensor (charFactor ψ) Y = ((ψ (-Y) : Circle) : ℂ) := by
  obtain ⟨S,hS⟩ := exists_finset_addChar_eq_one_of_mem_kpAwayIntegralZeroAdeles ψ hψ
  have hs := (char_standard ψ hψ).finite Y
  have hy : ∀ᶠ v in cofinite, kpAdeleEval v Y ∈ O v := (kpNumberFieldAdeleHomeomorph.symm Y).eventually
  let T := S ∪ hs.toFinset ∪ (eventually_cofinite.mp hy).toFinset
  let a := fun v : V => kpAdeleSingle v (-kpAdeleEval v Y)
  have he (v : V) : kpAdeleEval v (∑ w ∈ T, a w) = if v ∈ T then -kpAdeleEval v Y else 0 := by
    rw [map_sum]
    have he (w : V) : kpAdeleEval v (a w) = if w = v then -kpAdeleEval v Y else 0 := by
      by_cases hw : w = v
      · subst w; simp [a, kpAdeleEval_kpAdeleSingle_self]
      · simp only [a, kpAdeleEval_kpAdeleSingle, Pi.single_eq_of_ne (Ne.symm hw), ite_eq_right hw]
    simp_rw [he]
    simp
  have hzero : ψ (-Y - ∑ w ∈ T, a w) = 1 := by
    apply hS
    constructor
    · intro v hv
      rw [map_sub, map_neg, he, ite_eq_left (show v ∈ T from
        Finset.mem_union_left _ (Finset.mem_union_left _ hv)), sub_self]
    · intro v _
      rw [map_sub, map_neg, he]
      split
      · rw [sub_self]; exact zero_mem _
      · next hv =>
        rw [sub_zero]
        apply (O v).neg_mem
        by_contra hn
        exact hv (Finset.mem_union_right _ ((eventually_cofinite.mp hy).mem_toFinset.mpr hn))
  have hsum (A : Finset V) : ((ψ (∑ v ∈ A, a v) : Circle) : ℂ) =
      ∏ v ∈ A, charFactor ψ v (kpAdeleEval v Y) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert v A hv ih =>
      rw [Finset.sum_insert hv, Finset.prod_insert hv, ψ.map_add_eq_mul, Circle.coe_mul, ih]
      rfl
  have heq : ψ (-Y) = ψ (∑ v ∈ T, a v) := by
    conv_lhs => rw [← sub_add_cancel (-Y) (∑ v ∈ T, a v), ψ.map_add_eq_mul, hzero, one_mul]
  rw [heq, hsum]
  exact finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (hs.mem_toFinset.mpr hv))

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  (hA : ∀ a : rootsOfUnity n K, a ^ n = 1) {σ : RationalGL K 2 →* D.cocycle.Extension}
  (U : letI := D.adelicTopology
       UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (u : ∀ v : NumberFieldPlace K,
    Multiplicative (KTheory.placeCompletion K v) →* (D.localCocycle v).Extension)

local notation "P" => kpNumberFieldAdelicProjection D
local notation "E" => D.cocycle.Extension
local notation "wK" => GroupScheme.GeneralLinear.permGL K (Fin.revPerm : Equiv.Perm (Fin 2))

def UpperLaw : Prop := ∀ v x,
    u v x ∈ kpRankTwoWhittakerLocalUnipotent D U v ∧
      ((projection (D.localCocycle v) (u v x) : RationalGL (F v) 2) :
        Matrix (Fin 2) (Fin 2) (F v)) 0 1 = Multiplicative.toAdd x

theorem upper_component (hu : UpperLaw D U u) (Y : Adeles K) (v : V) :
    kpWeylUnipotentFamily D hA (fun _ : Root => Y) v = u v (Multiplicative.ofAdd (kpAdeleEval v Y)) := by
  let := D.adelicTopology
  obtain ⟨⟨X,hX⟩, hx⟩ := hu v (Multiplicative.ofAdd (kpAdeleEval v Y))
  rw [show Classical.decEq V = (inferInstance : DecidableEq V) from Subsingleton.elim _ _] at hX
  obtain ⟨m,hm⟩ := mem_kpLocalLiftedUnipotent_of_localEmbedding_eq D hA v (rfl : 1 + 1 = 2)
    (U.isUnipotentLift rfl) hX.symm
  rw [← hm, projection_kpLocalUpperUnipotentLift] at hx
  rw [kpWeylUnipotentFamily_apply, ← hm]
  congr 1
  apply unitriangularEntryEquiv.injective
  funext ij
  have hij := ij.2
  obtain ⟨h0,h1⟩ := (show ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 by decide) _ _ hij
  rw [unitriangularEntryEquiv_apply, unitriangularEntryEquiv_apply, h0, h1,
    weylInversionUnipotent_val, Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    zero_add, root_entry]
  exact hx.symm

include hA in
theorem upper_level (hu : UpperLaw D U u) (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    (b : F v) (hb : b ∈ O v) : u v (Multiplicative.ofAdd b) ∈ D.liftedLevel v := by
  have hh := kpWeylUnipotentFamily_apply_mem_liftedLevel D hA hv
    (fun _ : Root => kpAdeleSingle v b) (fun _ => by rwa [kpAdeleEval_kpAdeleSingle_self])
  rwa [upper_component D hA U u hu, kpAdeleEval_kpAdeleSingle_self] at hh

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension] in
theorem weyl_scalar (hσ : ∀ γ, P (σ γ) = AdelicGL.rational K 2 γ) (w : D.RestrictedLocalCovers)
    (hw : ∀ v, projection (D.localCocycle v) (w v) = permutation 2 (F v) Fin.revPerm) :
    ∃ a : rootsOfUnity n K, (σ wK)⁻¹ = inl D.cocycle a * D.coverMap w := by
  have he : P ((σ wK)⁻¹) = P (D.coverMap w) := by
    apply kpAdelicGL_ext
    intro v
    rw [map_inv, hσ, map_inv, kpAdelicGLEval_rational, GroupScheme.GeneralLinear.map_permGL,
      permGL_eq_permutation, ← map_inv, show (Fin.revPerm : Equiv.Perm (Fin 2))⁻¹ = Fin.revPerm by decide]
    rw [kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
    exact (hw v).symm
  have h1 := (kpNumberFieldAdelicProjection_eq_one_iff D ((σ wK)⁻¹ * (D.coverMap w)⁻¹)).mp
    (by rw [map_mul, he, map_inv, mul_inv_cancel])
  exact ⟨((σ wK)⁻¹ * (D.coverMap w)⁻¹).left, by rw [← h1, inv_mul_cancel_right]⟩

variable (ψ : AddChar (Adeles K) Circle)
  (φ : ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℂ)
  (y w x : D.RestrictedLocalCovers)

def factor (v : V) (b : F v) : ℂ :=
  charFactor ψ v b * φ v (y v * w v * u v (Multiplicative.ofAdd b) * x v)

def Normalized : Prop := ∀ᶠ v in cofinite, ∀ k ∈ D.liftedLevel v, φ v k = 1

include hA in
theorem standard_factor (hu : UpperLaw D U u) (hψ : Continuous ψ) (hφ : Normalized D φ) :
    Standard (factor D u ψ φ y w x) := by
  filter_upwards [char_standard ψ hψ, hφ, y.eventually, w.eventually, x.eventually,
    eventually_kpNumberFieldTamePlaces n] with v hc hφv hy hw hx ht b hb
  rw [factor, hc _ hb, one_mul]
  exact hφv _ (mul_mem (mul_mem (mul_mem hy hw) (upper_level D hA U u hu v ht b hb)) hx)

omit [NeZero n] [∀ v, TopologicalSpace (D.localCocycle v).Extension] in
theorem aux_exists (hφ : Normalized D φ) (hn : ∀ v, φ v ≠ 0) :
    ∃ x' : D.RestrictedLocalCovers,
      (∀ v, factor D u ψ φ y w x' v 0 ≠ 0) ∧
      ∀ᶠ v in cofinite, factor D u ψ φ y w x' v = factor D u ψ φ y w x v := by
  classical
  have hz (v : V) : ∃ z, φ v z ≠ 0 := Function.ne_iff.mp (hn v)
  choose z hz using hz
  let r := fun v : V => if φ v (y v * w v * x v) = 0 then (y v * w v)⁻¹ * z v else x v
  have he : ∀ᶠ v in cofinite, r v = x v := by
    filter_upwards [hφ, y.eventually, w.eventually, x.eventually] with v hv hy hw hx
    exact ite_eq_right (by rw [hv _ (mul_mem (mul_mem hy hw) hx)]; exact one_ne_zero)
  let x' : D.RestrictedLocalCovers := ⟨r, by
    filter_upwards [he, x.eventually] with v hv hx
    exact hv.symm ▸ hx⟩
  refine ⟨x', fun v => ?_, ?_⟩
  · simp only [factor, charFactor, neg_zero, map_zero, AddChar.map_zero_eq_one, Circle.coe_one,
      one_mul, show Multiplicative.ofAdd (0 : F v) = 1 from rfl, map_one, mul_one]
    change φ v (y v * w v * r v) ≠ 0
    unfold r
    split
    · rw [mul_inv_cancel_left]; exact hz v
    · assumption
  · filter_upwards [he] with v hv
    funext b
    rw [factor, factor, show x' v = x v from hv]

include hA in
theorem jacquet_tensor (hu : UpperLaw D U u) (hψ : Continuous ψ) (hφ : Normalized D φ)
    {G : E → ℂ} (hpure : ∀ z : D.RestrictedLocalCovers, G (D.coverMap z) = ∏ᶠ v, φ v (z v))
    (a : rootsOfUnity n K) (hw : (σ wK)⁻¹ = inl D.cocycle a * D.coverMap w)
    (c : ℂ) (hgen : ∀ g, G (inl D.cocycle a * g) = c * G g) (Y : Adeles K) :
    letI := D.adelicTopology
    kpJacquetIntegrand U ψ (fun g => G (g * D.coverMap x)) (D.coverMap y) (fun _ : Root => Y) =
      c * tensor (factor D u ψ φ y w x) Y := by
  let := D.adelicTopology
  let z := y * w * kpWeylUnipotentFamily D hA (fun _ : Root => Y) * x
  have hfin : Function.HasFiniteMulSupport (fun v => φ v (z v)) := by
    apply eventually_cofinite.mp
    filter_upwards [hφ, z.eventually] with v hv hz
    exact hv _ hz
  have he : tensor (factor D u ψ φ y w x) Y = ((ψ (-Y) : Circle) : ℂ) * G (D.coverMap z) := by
    rw [hpure, ← tensor_char ψ hψ, tensor, tensor,
      ← finprod_mul_distrib ((char_standard ψ hψ).finite Y) hfin]
    apply finprod_congr
    intro v
    change _ = _ * φ v (y v * w v * kpWeylUnipotentFamily D hA (fun _ : Root => Y) v * x v)
    rw [upper_component D hA U u hu]
    rfl
  have hcomm := kpNumberFieldAdelicProjection_ker_commute D _
    (kpNumberFieldAdelicProjection_inl D a) (D.coverMap y)
  have hU : borelUnipotentLift U (weylInversionMatrix Fin.revPerm (fun _ : Root => Y)) =
      D.coverMap (kpWeylUnipotentFamily D hA (fun _ : Root => Y)) :=
    borelUnipotentLift_eq_coverMap_kpRestrictedUpperUnipotentFamily D hA U _
  rw [kpJacquetIntegrand, hw, hU, root_sum, ← mul_assoc, ← hcomm, he]
  simp only [z, map_mul, mul_assoc, hgen]
  ring

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : T2Space (Adeles K) := adeles_t2Space K

variable [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (m : Measure (Adeles K)) [m.IsAddHaarMeasure]
  (μ : ∀ v : KTheory.NumberFieldPlace K, @Measure (KTheory.placeCompletion K v) (borel _))

include hA in
theorem combine (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hu : UpperLaw D U u) (hψ : Continuous ψ) (hφ : Normalized D φ) (hn : ∀ v, φ v ≠ 0)
    {G : E → ℂ} (hpure : ∀ z : D.RestrictedLocalCovers, G (D.coverMap z) = ∏ᶠ v, φ v (z v))
    (a : rootsOfUnity n K) (hw : (σ wK)⁻¹ = inl D.cocycle a * D.coverMap w)
    (c : ℂ) (hc : c ≠ 0) (hgen : ∀ g, G (inl D.cocycle a * g) = c * G g)
    {d : ℂ} (hd : d ≠ 0) (hl : LimitFormula m μ d)
    (hG : @Continuous _ _ D.adelicTopology _ G)
    (hi : letI := D.adelicTopology
          ∀ z : D.RestrictedLocalCovers,
            Integrable (kpJacquetIntegrand U ψ (fun g => G (g * D.coverMap z)) (D.coverMap y))
              (Measure.pi fun _ => m)) :
    letI := D.adelicTopology
    let I := localIntegral μ (factor D u ψ φ y w x)
    (Multipliable fun v : FinitePlace K => I (.inl v)) ∧
      kpJacquetIntegral U m ψ (fun g => G (g * D.coverMap x)) (D.coverMap y) =
        c * d * (arch I * ∏' v : FinitePlace K, I (.inl v)) := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  let J := fun z : D.RestrictedLocalCovers =>
    kpJacquetIntegrand U ψ (fun g => G (g * D.coverMap z)) (D.coverMap y)
  let H := fun z : D.RestrictedLocalCovers => factor D u ψ φ y w z
  have he (z) : (J z) ∘ (MeasurableEquiv.funUnique Root (Adeles K)).symm =
      fun Y => c * tensor (H z) Y := by
    funext Y
    exact jacquet_tensor D hA U u ψ φ y w z hu hψ hφ hpure a hw c hgen Y
  have hm' : MeasurePreserving (MeasurableEquiv.funUnique Root (Adeles K))
      (Measure.pi fun _ : permutationInversions 2 (Fin.revPerm : Equiv.Perm (Fin 2))⁻¹ => m) m := by
    convert measurePreserving_funUnique m Root
  have hm := hm'.symm
  have hint (z) : Integrable (tensor (H z)) m := by
    have H' := hm.integrable_comp_of_integrable (g := J z) (hi z)
    rw [he] at H'
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) _).mp H'
  have hcont (z) : Continuous (tensor (H z)) := by
    have hñ := continuous_borelUnipotentLift_weylInversionMatrix U
      (Fin.revPerm : Equiv.Perm (Fin 2))
    have hψY : Continuous fun Y : Root → Adeles K =>
        ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ) :=
      continuous_subtype_val.comp
        (hψ.comp (continuous_simpleRootEntrySum.comp (continuous_weylInversionMatrix _)).neg)
    have hj : Continuous (J z) :=
      (hG.comp ((continuous_const.mul hñ).mul continuous_const)).mul hψY
    have hj' : Continuous (J z ∘ (MeasurableEquiv.funUnique Root (Adeles K)).symm) :=
      hj.comp (continuous_pi fun _ => continuous_id)
    rw [he] at hj'
    simpa only [inv_mul_cancel_left₀ hc] using hj'.const_mul c⁻¹
  have hs (z) : Standard (H z) := standard_factor D hA U u ψ φ y w z hu hψ hφ
  obtain ⟨x',hz,heq⟩ := aux_exists D u ψ φ y w x hφ hn
  have hp := multipliable m μ hd hl (H x) (hs x') (hint x') (hcont x') hz heq
  refine ⟨hp, ?_⟩
  change (∫ Y, J x Y ∂(Measure.pi fun _ => m)) = _
  refine (hm.integral_comp' (J x)).symm.trans ?_
  change (∫ Y, (J x ∘ (MeasurableEquiv.funUnique Root (Adeles K)).symm) Y ∂m) = _
  rw [he, integral_const_mul, integral_eq m μ hl (hs x) (hint x) hp, mul_assoc]

end Langlands.KazhdanPatterson.RankTwoProduct
