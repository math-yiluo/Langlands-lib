import Langlands.Covering.KazhdanPatterson.KPDiscreteArchimedeanFactorStatement
import Langlands.Covering.KazhdanPatterson.KPComplexSplittingFactors
import Langlands.Covering.KazhdanPatterson.KPSelectedArchimedeanGridProduct
import Langlands.Covering.KazhdanPatterson.KPIsotypicHeckeBoundProof
import Langlands.Covering.KazhdanPatterson.KPRestrictedFactorProof

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Analysis _root_.Topology
open Langlands.TraceFormula.IsotypicTrace Langlands.UnitaryOccurrence
open scoped _root_.InnerProductSpace Classical

attribute [local instance] trivialCoefficientAction

namespace RestrictedProductCocycleData

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData K A)

theorem continuous_restrictIn [∀ i, TopologicalSpace (D.localCocycle i).Extension]
    (S : Set ι) : Continuous (D.restrictIn S) := by
  let E := fun i => (D.localCocycle i).Extension
  let L := fun i => (D.liftedLevel i : Set (E i))
  let φ : ∀ i, E i → E i := fun i x => if i ∈ S then x else 1
  have hφ : ∀ᶠ i in cofinite, Set.MapsTo (φ i) (L i) (L i) := by
    refine Eventually.of_forall fun i x hx => ?_
    by_cases h : i ∈ S
    · simpa only [φ, ite_eq_left h] using hx
    · simp only [φ, ite_eq_right h]; exact (D.liftedLevel i).one_mem
  exact RestrictedProduct.mapAlong_continuous E E id tendsto_id φ hφ fun i => by
    by_cases h : i ∈ S
    · simp only [φ, ite_eq_left h]; exact continuous_id
    · simp only [φ, ite_eq_right h]; exact continuous_const

theorem restrictIn_single [DecidableEq ι] (S : Set ι) (i : ι) (x : (D.localCocycle i).Extension) :
    D.restrictIn S (RestrictedProduct.mulSingle D.liftedLevel i x) =
      if i ∈ S then RestrictedProduct.mulSingle D.liftedLevel i x else 1 := by
  apply RestrictedProduct.ext
  intro j
  by_cases h : j = i
  · subst j
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, restrictIn_apply_of_mem _ hi]
    · rw [ite_eq_right hi, restrictIn_apply_of_notMem _ hi]; rfl
  · have he := RestrictedProduct.mulSingle_eq_of_ne D.liftedLevel x h
    by_cases hj : j ∈ S
    · rw [restrictIn_apply_of_mem _ hj, he]
      split_ifs
      · exact he.symm
      · rfl
    · rw [restrictIn_apply_of_notMem _ hj]
      split_ifs
      · exact he.symm
      · rfl

end RestrictedProductCocycleData

private theorem trivial_hecke_finite {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (π : G →* (E →L[ℂ] E))
    (hπ : ∀ g, π g = 1) (L : Subgroup G) : FiniteDimensional ℂ (heckeAlgebra π L) := by
  have hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ := fun g x y => by rw [hπ]; rfl
  have he : (heckeAlgebra π L).toSubalgebra = ⊥ := by
    apply le_bot_iff.mp
    apply heckeAlgebra_le hu
    intro g
    have he : heckeOp π L g = 1 := by
      ext1 x
      rw [heckeOp_apply, hπ]
      exact proj_coe x
    rw [he]; exact one_mem _
  change FiniteDimensional ℂ (heckeAlgebra π L).toSubalgebra
  rw [he]
  infer_instance

theorem kpDenseRestrictedIntertwiners {G E V : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V)
    (X : Submodule ℂ E) (hc : IsClosed (X : Set E)) (π : G →* (X →L[ℂ] X))
    (hd : let H : Set (V →ₗ[ℂ] E) := {T | ∃ h : ∀ x, T x ∈ X,
      ∀ g x, T (τ g x) = (π g ⟨T x, h x⟩ : E)}
      X ≤ (⨆ T ∈ H, LinearMap.range T).topologicalClosure) :
    let H : Set (V →ₗ[ℂ] X) := {T | ∀ g x, T (τ g x) = π g (T x)}
    (⨆ T ∈ H, LinearMap.range T).topologicalClosure = ⊤ := by
  intro H
  let Y := (⨆ T ∈ H, LinearMap.range T).topologicalClosure
  have hle : X ≤ Y.map X.subtype := by
    refine hd.trans (Submodule.topologicalClosure_minimal _ ?_ ?_)
    · refine iSup_le fun T => iSup_le fun ⟨h, ht⟩ => ?_
      let t := T.codRestrict X h
      have hm : t ∈ H := fun g x => Subtype.ext (ht g x)
      rintro _ ⟨x, rfl⟩
      exact ⟨t x, Submodule.le_topologicalClosure _
        ((le_iSup₂_of_le t hm le_rfl : LinearMap.range t ≤ ⨆ T ∈ H, LinearMap.range T)
          ⟨x, rfl⟩), rfl⟩
    · exact hc.isClosedEmbedding_subtypeVal.isClosedMap _ (Submodule.isClosed_topologicalClosure _)
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := hle x.property
  exact (show y = x from Subtype.ext he) ▸ hy

theorem kpArchPartMem {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {A : Type} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (hr : r ≠ 0) (z : D.RestrictedLocalCovers) :
    D.coverMap (D.restrictIn (kpArchimedeanPlaces K) z) ∈ kpPureArchimedeanSubgroup D := by
  cases r with
  | zero => contradiction
  | succ m => exact finite_projection_kpSelectedArchimedeanGridRight D z

set_option maxHeartbeats 8500000 in
/-- Isolate the archimedean action by compression of the restricted product
of finite actions on the given summand. -/
theorem kpDiscreteArchimedeanFactor : KPDiscreteArchimedeanFactorStatement := by
  intro K _ _ n r _ A _ _ D σ _ _ hr hA hσ hOpen hπ ν hν _ X hX hsmall hloc R B
  obtain ⟨S, hloc⟩ := hloc
  let := D.adelicTopology
  let : CompleteSpace X := hX.1.completeSpace_coe
  let : Nontrivial X := Submodule.nontrivial_iff_ne_bot.mpr hX.2.1
  let V := kpArchimedeanPlaces K
  have hV : V.Finite := Set.finite_range _
  let P := R.comp B
  let H := R.comp (kpPureArchimedeanSubgroup D).subtype
  have hu : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    restrictAction_inner (kpL2RightOperator ν hν) X hX.2.2.1
      (fun g => (kpL2RightTranslate ν hν g).inner_map_map)
  have hc : ∀ x, Continuous fun b => P b x := fun x =>
    ((continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x.val).comp
      (D.continuous_coverMap.comp (D.continuous_restrictIn Vᶜ))).subtype_mk _
  have hcomm : ∀ h b, Commute (H h) (P b) := fun h b =>
    (kpCommute_archimedean_finite D h.val (B b) h.property
      (coverMap_restrictIn_compl_mem_kpFiniteAdelicCover D b)).map R
  have hi : ∀ Q : Submodule ℂ X, IsClosed (Q : Set X) → (∀ b, ∀ x ∈ Q, P b x ∈ Q) →
      (∀ h, ∀ x ∈ Q, H h x ∈ Q) → Q = ⊥ ∨ Q = ⊤ := by
    intro Q hQ hb hh
    apply restrictAction_irreducible (kpL2RightOperator ν hν) X hX.2.2.1 hX.2.2.2 Q hQ
    intro g x hx
    obtain ⟨b, rfl⟩ := D.coverMap_surjective g
    change R (D.coverMap b) x ∈ Q
    rw [← D.coverMap_restrictIn_mul_restrictIn_compl V b, map_mul]
    exact hh ⟨_, kpArchPartMem D hr b⟩ _ (hb b x hx)
  let p := fun i => P.comp (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i)
  have he (i) (hi : i ∉ V) : p i = R.comp (D.localEmbedding i) := by
    ext1 g
    change R (D.coverMap (D.restrictIn Vᶜ (RestrictedProduct.mulSingle D.liftedLevel i g))) = _
    rw [D.restrictIn_single, ite_eq_left (Set.mem_compl hi)]
    rfl
  have hbound (i) (hi : i ∉ V) (L : OpenSubgroup (D.localCocycle i).Extension)
      (hL : IsCompact (L : Set (D.localCocycle i).Extension)) :
      let C := heckeAlgebra (p i) L.toSubgroup
      FiniteDimensional ℂ C ∧ (i ∉ S → L.toSubgroup = D.liftedLevel i →
        ∀ a ∈ C, ∃ c : ℂ, a = c • 1) := by
    obtain ⟨W, _, _, τ, hadm, hτ, hs⟩ := hloc i hi
    let t := p i
    have hd : let Hom : Set (W →ₗ[ℂ] X) := {T | ∀ g x, T (τ g x) = t g (T x)}
        (⨆ T ∈ Hom, LinearMap.range T).topologicalClosure = ⊤ := by
      apply kpDenseRestrictedIntertwiners τ X hX.1 t
      refine hτ.2.trans (Submodule.topologicalClosure_mono ?_)
      refine iSup_le fun T => iSup_le fun hT => ?_
      refine le_iSup₂_of_le T ⟨hT.1, ?_⟩ le_rfl
      intro g x
      unfold t
      rw [he i hi]
      exact hT.2 g x
    obtain ⟨hfin, -, hsc⟩ := kpIsotypicHeckeBound _ X t (fun g => hu (B (RestrictedProduct.mulSingle D.liftedLevel i g))) W τ hadm hd L hL
    exact ⟨hfin, fun h h' => hsc (by rw [h']; exact (hs h).2)⟩
  have hsmall' : ∀ i, ∀ U ∈ 𝓝 (1 : (D.localCocycle i).Extension),
      ∃ L : Subgroup (D.localCocycle i).Extension, (L : Set (D.localCocycle i).Extension) ⊆ U ∧
        FiniteDimensional ℂ (heckeAlgebra (p i) L) := by
    intro i U hU
    by_cases hi : i ∈ V
    · refine ⟨⊥, ?_, trivial_hecke_finite _ ?_ _⟩
      · intro x hx
        rw [Subgroup.mem_bot.mp hx]; exact mem_of_mem_nhds hU
      · intro g
        change R (D.coverMap (D.restrictIn Vᶜ (RestrictedProduct.mulSingle D.liftedLevel i g))) = 1
        rw [D.restrictIn_single, ite_eq_right (Set.notMem_compl_iff.mpr hi), map_one, map_one]
    · have h := hsmall i hi U hU
      exact ⟨h.choose.toSubgroup, h.choose_spec.2, (hbound i hi h.choose h.choose_spec.1).1⟩
  have ha : ∀ᶠ i in cofinite, FiniteDimensional ℂ (heckeAlgebra (p i) (D.liftedLevel i)) ∧
      ∀ a ∈ heckeAlgebra (p i) (D.liftedLevel i), ∃ c : ℂ, a = c • 1 := by
    filter_upwards [hOpen, hV.compl_mem_cofinite, S.finite_toSet.compl_mem_cofinite] with i ho hi hs
    obtain ⟨W, _, _, τ, _, _, h⟩ := hloc i hi
    have hb := hbound i hi ⟨D.liftedLevel i, ho⟩ (h hs).1
    exact ⟨hb.1, hb.2 hs rfl⟩
  obtain ⟨W, hirr, hcoeff, T, hT⟩ := kpRestrictedFactor (KTheory.NumberFieldPlace K)
    (fun i => (D.localCocycle i).Extension) D.liftedLevel (kpPureArchimedeanSubgroup D) X P H
    (fun b => hu (B b)) hc (fun h => hu h.val) hcomm hi hsmall' ha
  refine ⟨W, hirr, hcoeff, T ∪ hV.toFinset, ?_⟩
  intro b hb x hx
  have heq : D.restrictIn Vᶜ b = b := by
    apply RestrictedProduct.ext
    intro i
    by_cases hi : i ∈ V
    · rw [D.restrictIn_apply_of_notMem _ (Set.notMem_compl_iff.mpr hi)]
      exact (hb.2 i (Finset.mem_union.mpr (.inr (hV.mem_toFinset.mpr hi)))).symm
    · exact D.restrictIn_apply_of_mem _ (Set.mem_compl hi)
  have he' := hT b hb.1 (fun i hi => hb.2 i (Finset.mem_union.mpr (.inl hi))) x hx
  change R (D.coverMap (D.restrictIn Vᶜ b)) x = x at he'
  rwa [heq] at he'

end Langlands.KazhdanPatterson
