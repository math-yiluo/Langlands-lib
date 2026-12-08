import Langlands.Covering.KazhdanPatterson.KPAdelicTorusLocalTopology
import Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianProof
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumannCenter
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.GroupTheory.RestrictedProductLocalCharts

/-!
# Neighborhoods of the identity in the adelic covered torus

Local power-center elements give central factors in adelic neighborhoods.
The restricted product of local maximal abelian subgroups is open in the
adelic torus when the local levels and projections have their usual topology.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology NumberField KTheory
open Langlands.Global
open GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct Topology

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]

local notation "V" => NumberFieldPlace K
local notation "E" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A)

private theorem kpNumberFieldAdelicProjection_localDiagonal (v : V)
    (x : (D.localCocycle v).Extension) (t : Fin r → (E v)ˣ)
    (hx : x.right = diagonalMatrixUnits (E v) t) :
    kpNumberFieldAdelicProjection D (D.localEmbedding v x) =
      diagonalMatrixUnits (Adeles K) (fun i => kpPlaceIdeleInclusion v (t i)) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change kpNumberFieldAdelicProjection D (D.localEmbedding v x) i j =
    Matrix.diagonal (fun k => (kpPlaceIdeleInclusion v (t k) : Adeles K)) i j
  rw [kpNumberFieldAdelicProjection_apply, D.localEmbedding_right,
    kpNumberFieldAdelicLinearHomeomorph_apply]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    change kpNumberFieldAdeleEquiv _ =
      kpNumberFieldAdeleEquiv (RestrictedProduct.mulSingle (fun q : V => (O q).toSubmonoid) v
        (t i).val)
    apply congrArg (kpNumberFieldAdeleEquiv (K := K))
    apply RestrictedProduct.ext
    intro w
    rw [adelicLinearOfRestricted_apply]
    by_cases hw : w = v
    · subst w
      rw [RestrictedProduct.mulSingle_eq_same, RestrictedProduct.mulSingle_eq_same, hx,
        diagonalMatrixUnits_val, Matrix.diagonal_apply_eq]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw, RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      simp
  · rw [Matrix.diagonal_apply_ne _ hij, ← map_zero (kpNumberFieldAdeleEquiv (K := K))]
    apply congrArg (kpNumberFieldAdeleEquiv (K := K))
    apply RestrictedProduct.ext
    intro w
    rw [adelicLinearOfRestricted_apply]
    change (RestrictedProduct.mulSingle
      (adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r) v x.right w) i j = 0
    by_cases hw : w = v
    · subst w
      rw [RestrictedProduct.mulSingle_eq_same, hx, diagonalMatrixUnits_val, Matrix.diagonal_apply_ne _ hij]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      simp [hij]

/-- Insertion at a single place sends the local power-center preimage to the adelic one. -/
theorem localEmbedding_mem_kpPowerCenterPreimage (c : ℤ) (v : V)
    {x : (D.localCocycle v).Extension} (hx : x ∈ kpLocalPowerCenterPreimage D c v) :
    D.localEmbedding v x ∈ kpPowerCenterPreimage D c := by
  obtain ⟨t, ht, hxt⟩ := hx
  change kpNumberFieldAdelicProjection D (D.localEmbedding v x) ∈ kpPowerCenterImage K r n c
  rw [kpNumberFieldAdelicProjection_localDiagonal D v x t hxt.symm]
  exact ⟨_, piMap_mem_torusScalarPowerSubgroup (kpPlaceIdeleInclusion v) c n ht, rfl⟩

/-- A finitely supported family in the local power-center preimages maps into the adelic
power-center preimage. -/
theorem coverMap_mem_kpPowerCenterPreimage_of_finite_support (c : ℤ) (S : Finset V)
    (x : D.RestrictedLocalCovers) (hx : ∀ v, x v ∈ kpLocalPowerCenterPreimage D c v)
    (hS : ∀ v ∉ S, x v = 1) : D.coverMap x ∈ kpPowerCenterPreimage D c := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have he : x = 1 := by
      apply RestrictedProduct.ext
      intro v
      exact hS v (Finset.notMem_empty v)
    rw [he, map_one]
    exact Subgroup.one_mem _
  | @insert v S hv ih =>
    let m := RestrictedProduct.mulSingle D.liftedLevel v (x v)
    let y := m⁻¹ * x
    have hy (q : V) : y q ∈ kpLocalPowerCenterPreimage D c q := by
      apply Subgroup.mul_mem _ (Subgroup.inv_mem _ ?_) (hx q)
      by_cases h : q = v
      · subst q
        simpa only [m, RestrictedProduct.mulSingle_eq_same] using hx v
      · rw [show m q = 1 from RestrictedProduct.mulSingle_eq_of_ne _ _ h]
        exact Subgroup.one_mem _
    have hSy (q : V) (hq : q ∉ S) : y q = 1 := by
      change (m q)⁻¹ * x q = 1
      by_cases h : q = v
      · subst q
        rw [show m v = x v from RestrictedProduct.mulSingle_eq_same _ _ _, inv_mul_cancel]
      · rw [show m q = 1 from RestrictedProduct.mulSingle_eq_of_ne _ _ h,
          hS q (by simpa only [Finset.mem_insert, not_or] using And.intro h hq), inv_one, mul_one]
    have hxy : x = m * y := (mul_inv_cancel_left m x).symm
    rw [hxy, map_mul]
    exact Subgroup.mul_mem _ (localEmbedding_mem_kpPowerCenterPreimage D c v (hx v)) (ih y hy hSy)

variable (H : ∀ v, Subgroup (D.localCocycle v).Extension)

omit [NeZero n] in
private theorem mem_kpLocalMaximalAbelian_of_commutes (hH : IsKPLocalMaximalAbelianFamily D H)
    (v : V) {x : (D.localCocycle v).Extension} (hx : x ∈ kpLocalTorusPreimage D v)
    (hcomm : ∀ z ∈ H v, Commute x z) : x ∈ H v := by
  let B : Subgroup (D.localCocycle v).Extension :=
    Subgroup.closure (insert x (H v : Set (D.localCocycle v).Extension))
  have hp : (insert x (H v : Set (D.localCocycle v).Extension)).Pairwise Commute := by
    intro a ha b hb _
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Commute.refl _
    · exact hcomm b hb
    · exact (hcomm a ha).symm
    · exact hH.2.1 v a ha b hb
  have hB := Subgroup.isMulCommutative_closure hp
  have hbc (a) (ha : a ∈ B) (b) (hb : b ∈ B) : a * b = b * a :=
    Subgroup.mem_centralizer_iff.mp
      (Subgroup.le_centralizer_iff_isMulCommutative.mpr hB hb) a ha
  exact hH.2.2.1 v B (fun z hz => Subgroup.subset_closure (Set.mem_insert_of_mem x hz))
    ((Subgroup.closure_le _).mpr (Set.insert_subset_iff.mpr ⟨hx, hH.1 v⟩)) hbc
    (Subgroup.subset_closure (Set.mem_insert x _))

/-- Local maximal abelian subgroups contain the local power-center preimages whenever the
adelic power-center preimage is central in the adelic torus. -/
theorem kpLocalPowerCenterPreimage_le_of_adelic_central
    (c : ℤ) (hH : IsKPLocalMaximalAbelianFamily D H)
    (hcentral : ∀ a ∈ kpPowerCenterPreimage D c, ∀ b ∈ kpAdelicTorusPreimage D,
      Commute a b) (v : V) : kpLocalPowerCenterPreimage D c v ≤ H v := by
  intro x hx
  apply mem_kpLocalMaximalAbelian_of_commutes D H hH v
    (kpLocalPowerCenterPreimage_le_kpLocalTorusPreimage D c v hx)
  intro z hz
  have hz' := kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hH.1
    (localEmbedding_mem_kpAdelicLocalProduct D H v hz)
  have h := hcentral _ (localEmbedding_mem_kpPowerCenterPreimage D c v hx) _ hz'
  apply D.localEmbedding_injective v
  simpa only [map_mul] using h.eq

section Topology

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable (hOpen : ∀ᶠ v in cofinite,
  IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))

include hOpen in
/-- The adelic restricted product of the local maximal abelian subgroups is open in the
covered torus, provided it contains each local power-center preimage. -/
theorem isOpen_kpAdelicLocalProduct (c : ℤ) (hH : IsKPLocalMaximalAbelianFamily D H)
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hP : ∀ v, kpLocalPowerCenterPreimage D c v ≤ H v) :
    IsOpen ((kpAdelicLocalProduct D H).subgroupOf (kpAdelicTorusPreimage D) :
      Set (kpAdelicTorusPreimage D)) := by
  let : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  have hHopen (v : V) : IsOpen ((H v).subgroupOf (kpLocalTorusPreimage D v) :
      Set (kpLocalTorusPreimage D v)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    refine Filter.mem_of_superset ((isOpen_kpLocalPowerCenterPreimage D c v (hπ v)).mem_nhds
      (Subgroup.one_mem _)) ?_
    exact fun _ hx => hP v hx
  choose W hW hWeq using fun v => isOpen_induced_iff.mp (hHopen v)
  let good : Set V := {v | IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension) ∧
    D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v}
  have hgood : ∀ᶠ v in cofinite, v ∈ good := hOpen.and hH.2.2.2
  let U (v : V) : Set (D.localCocycle v).Extension := if v ∈ good then D.liftedLevel v else W v
  have hU (v : V) : IsOpen (U v) := by
    by_cases hv : v ∈ good
    · simp only [U, ite_eq_left hv]
      exact hv.1
    · simp only [U, ite_eq_right hv]
      exact hW v
  have hUn (v : V) : (1 : (D.localCocycle v).Extension) ∈ U v := by
    by_cases hv : v ∈ good
    · simp only [U, ite_eq_left hv]
      exact Subgroup.one_mem _
    · simp only [U, ite_eq_right hv]
      have h := (Subgroup.one_mem ((H v).subgroupOf (kpLocalTorusPreimage D v)))
      exact (Set.ext_iff.mp (hWeq v) (1 : kpLocalTorusPreimage D v)).mpr h
  have hUL (v : V) {z : (D.localCocycle v).Extension}
      (hz : z ∈ U v) (hzT : z ∈ kpLocalTorusPreimage D v) : z ∈ H v := by
    by_cases hv : v ∈ good
    · simp only [U, ite_eq_left hv] at hz
      exact hv.2 ⟨hz, hzT⟩
    · simp only [U, ite_eq_right hv] at hz
      exact (Set.ext_iff.mp (hWeq v) ⟨z, hzT⟩).mp hz
  let B : Set D.RestrictedLocalCovers := RestrictedProduct.coordinateBox U
  have hB : IsOpen B := RestrictedProduct.isOpen_coordinateBox U hU (hgood.mono fun v hv => by
    simp only [U, ite_eq_left hv]
    exact Set.Subset.rfl)
  have hQ : IsOpen (D.coverMap '' B) := (D.coverMap_isOpenQuotientMap hOpen).isOpenMap _ hB
  have hOne : (1 : D.cocycle.Extension) ∈ D.coverMap '' B := ⟨1, hUn, D.coverMap.map_one⟩
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine Filter.mem_of_superset ((hQ.preimage continuous_subtype_val).mem_nhds hOne) ?_
  rintro t ⟨x, hx, hxt⟩
  refine ⟨x, fun v => hUL v (hx v) ?_, hxt⟩
  have he := (mem_kpAdelicTorusPreimage_iff D _).mp t.property v
  rw [← hxt, D.coverMap_right_apply] at he
  exact he

omit [NeZero n] [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
include hOpen in
private theorem exists_coordinateBox_subset {W : Set D.RestrictedLocalCovers}
    (hW : W ∈ 𝓝 (1 : D.RestrictedLocalCovers)) :
    ∃ U : ∀ v, Set (D.localCocycle v).Extension, (∀ v, IsOpen (U v)) ∧
      (∀ v, 1 ∈ U v) ∧ (∀ᶠ v in cofinite, U v = (D.liftedLevel v : Set _)) ∧
      RestrictedProduct.coordinateBox (A := fun v => (D.liftedLevel v : Set _)) U ⊆ W := by
  let A' (v : V) : Set (D.localCocycle v).Extension := D.liftedLevel v
  let B (v : V) : Set (D.localCocycle v).Extension :=
    if IsOpen (A' v) then A' v else Set.univ
  have hB (v : V) : IsOpen (B v) := by
    by_cases h : IsOpen (A' v)
    · simpa only [B, ite_eq_left h] using h
    · simpa only [B, ite_eq_right h] using (isOpen_univ : IsOpen (Set.univ : Set
        (D.localCocycle v).Extension))
  have h1 (v : V) : (1 : (D.localCocycle v).Extension) ∈ B v := by
    dsimp only [B]
    split_ifs
    · exact Subgroup.one_mem _
    · exact Set.mem_univ _
  have hBL : ∀ᶠ v in cofinite, B v = (D.liftedLevel v : Set _) :=
    hOpen.mono fun v hv => ite_eq_left hv
  let e := RestrictedProduct.coordinateBoxHomeomorph B
    (hBL.mono fun _ hv => hv.le)
  let f : (∀ v, B v) → D.RestrictedLocalCovers := fun z => (e z).val
  let z₀ : ∀ v, B v := fun v => ⟨1, h1 v⟩
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hf1 : f z₀ = 1 := by
    apply RestrictedProduct.ext
    intro v
    rfl
  have hW' : f ⁻¹' W ∈ 𝓝 z₀ := hf.continuousAt.preimage_mem_nhds (by rwa [hf1])
  rw [nhds_pi, Filter.mem_pi] at hW'
  obtain ⟨I, hI, t, ht, htW⟩ := hW'
  choose R hR hRt using fun v => (mem_nhds_subtype (B v) (z₀ v) (t v)).mp (ht v)
  choose O' hOR hO hO1 using fun v => mem_nhds_iff.mp (hR v)
  let U (v : V) := if v ∈ I then B v ∩ O' v else B v
  refine ⟨U, ?_, ?_, (hBL.and hI.eventually_cofinite_notMem).mono ?_, ?_⟩
  · intro v
    dsimp only [U]
    split_ifs
    · exact (hB v).inter (hO v)
    · exact hB v
  · intro v
    dsimp only [U]
    split_ifs
    · exact ⟨h1 v, hO1 v⟩
    · exact h1 v
  · rintro v ⟨hv, hvI⟩
    simpa only [U, ite_eq_right hvI] using hv
  · intro x hx
    have hxB (v : V) : x v ∈ B v := by
      have h := hx v
      dsimp only [U] at h
      split_ifs at h
      · exact h.1
      · exact h
    let z : ∀ v, B v := fun v => ⟨x v, hxB v⟩
    have hz : z ∈ I.pi t := by
      intro v hv
      have hvU := hx v
      simp only [U, ite_eq_left hv] at hvU
      exact hRt v (hOR v hvU.2)
    have hxz : f z = x := by
      apply RestrictedProduct.ext
      intro v
      rfl
    have h := htW hz
    change f z ∈ W at h
    rwa [hxz] at h

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem infinite_coverMap_eq_one_iff (x : D.RestrictedLocalCovers) :
    AdelicGL.infinite K r (kpNumberFieldAdelicProjection D (D.coverMap x)) = 1 ↔
      ∀ w : NumberField.InfinitePlace K, (x (.inr w)).right = 1 := by
  have hentry (i j : Fin r) (w : NumberField.InfinitePlace K) :
      AdelicGL.infinite K r (kpNumberFieldAdelicProjection D (D.coverMap x)) i j w =
        (x (.inr w)).right i j := by
    change (kpNumberFieldAdelicProjection D (D.coverMap x) i j).1 w = _
    rw [kpNumberFieldAdelicProjection_apply, kpNumberFieldAdelicLinearHomeomorph_apply]
    change (D.coverMap x).right (.inr w) i j = _
    rw [D.coverMap_right_apply]
  have hone (i j : Fin r) (w : NumberField.InfinitePlace K) :
      (1 : InfiniteAdelicGL K r) i j w = (1 : GeneralLinear r (E (.inr w))) i j := by
    rw [Units.val_one, Units.val_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> rfl
  constructor
  · intro h w
    apply Units.ext
    apply Matrix.ext
    intro i j
    have h' := congrArg (fun g : InfiniteAdelicGL K r => g i j w) h
    change AdelicGL.infinite K r (kpNumberFieldAdelicProjection D (D.coverMap x)) i j w =
      (1 : InfiniteAdelicGL K r) i j w at h'
    rw [hentry, hone] at h'
    exact h'
  · intro h
    apply Units.ext
    apply Matrix.ext
    intro i j
    funext w
    exact (hentry i j w).trans (congrArg (fun g : GeneralLinear r (E (.inr w)) =>
      g i j) (h w)) |>.trans (hone i j w).symm

include hOpen in
/-- A neighborhood in the covered adelic torus contains a subgroup with trivial archimedean
projection. A smaller neighborhood factors through that subgroup and the power-center preimage,
and its elements with trivial archimedean projection already lie in the subgroup. -/
theorem kpAdelicTorus_small (c : ℤ)
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (U : Set (kpAdelicTorusPreimage D)) (hU : U ∈ 𝓝 (1 : kpAdelicTorusPreimage D)) :
    ∃ L : Subgroup (kpAdelicTorusPreimage D), (L : Set _) ⊆ U ∧
      (∀ u ∈ L, AdelicGL.infinite K r (kpNumberFieldAdelicProjection D u) = 1) ∧
      ∃ N ∈ 𝓝 (1 : kpAdelicTorusPreimage D), ∀ y ∈ N,
        (AdelicGL.infinite K r (kpNumberFieldAdelicProjection D y) = 1 → y ∈ L) ∧
          ∃ a : kpAdelicTorusPreimage D, a.val ∈ kpPowerCenterPreimage D c ∧
            ∃ l ∈ L, y = a * l := by
  let T := kpAdelicTorusPreimage D
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_subtype (T : Set D.cocycle.Extension) (1 : T) U).mp hU
  change W ∈ 𝓝 (1 : D.cocycle.Extension) at hW
  have hpre : D.coverMap ⁻¹' W ∈ 𝓝 (1 : D.RestrictedLocalCovers) :=
    (D.continuous_coverMap.continuousAt (x := 1)).preimage_mem_nhds (by simpa only [map_one] using hW)
  obtain ⟨B, hB, hB1, hBL, hBW⟩ := exists_coordinateBox_subset D hOpen hpre
  have hfinite (v : Langlands.Global.FinitePlace K) :
      ∃ F : OpenSubgroup (D.localCocycle (.inl v)).Extension, (F : Set _) ⊆ B (.inl v) ∧
        (B (.inl v) = (D.liftedLevel (.inl v) : Set _) → F.toSubgroup = D.liftedLevel (.inl v)) := by
    by_cases hv : B (.inl v) = (D.liftedLevel (.inl v) : Set _)
    · have hL : IsOpen (D.liftedLevel (.inl v) : Set (D.localCocycle (.inl v)).Extension) := by
        rw [← hv]
        exact hB (.inl v)
      exact ⟨⟨D.liftedLevel (.inl v), hL⟩, hv.ge, fun _ => rfl⟩
    · obtain ⟨F, hF⟩ := kpFiniteCover_exists_openSubgroup_subset D v (hπ _)
        ((hB (.inl v)).mem_nhds (hB1 (.inl v)))
      exact ⟨F, hF, fun h => (hv h).elim⟩
  choose F hFB hFL using hfinite
  have harch (w : NumberField.InfinitePlace K) :
      ∃ J : Set (D.localCocycle (.inr w)).Extension, IsOpen J ∧ 1 ∈ J ∧ J ⊆ B (.inr w) ∧
        Set.InjOn (projection (D.localCocycle (.inr w))) J ∧
        ∀ x ∈ J, x ∈ kpLocalTorusPreimage D (.inr w) →
          x ∈ kpLocalPowerCenterPreimage D c (.inr w) := by
    let v : V := .inr w
    obtain ⟨R, hR, hRP⟩ := isOpen_induced_iff.mp (isOpen_kpLocalPowerCenterPreimage D c v (hπ v))
    have hR1 : (1 : (D.localCocycle v).Extension) ∈ R :=
      (Set.ext_iff.mp hRP (1 : kpLocalTorusPreimage D v)).mpr (Subgroup.one_mem _)
    obtain ⟨I, hI, hI1, hIinj⟩ := (hπ v).isLocallyInjective 1
    refine ⟨B v ∩ (R ∩ I), (hB v).inter (hR.inter hI), ⟨hB1 v, hR1, hI1⟩,
      Set.inter_subset_left, hIinj.mono (fun _ hx => hx.2.2), ?_⟩
    intro x hx hxT
    exact (Set.ext_iff.mp hRP ⟨x, hxT⟩).mp hx.2.1
  choose J hJ hJ1 hJB hJinj hJP using harch
  let X : ∀ v : V, Set (D.localCocycle v).Extension
    | .inl v => F v
    | .inr w => J w
  have hX (v : V) : IsOpen (X v) := by
    cases v with
    | inl v => exact (F v).isOpen
    | inr w => exact hJ w
  have hX1 (v : V) : (1 : (D.localCocycle v).Extension) ∈ X v := by
    cases v with
    | inl v => exact (F v).one_mem
    | inr w => exact hJ1 w
  have hXB (v : V) : X v ⊆ B v := by
    cases v with
    | inl v => exact hFB v
    | inr w => exact hJB w
  let S : Finset V := Finset.univ.image Sum.inr
  have hS (w : NumberField.InfinitePlace K) : Sum.inr w ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_univ w)
  have hXL : ∀ᶠ v in cofinite, (D.liftedLevel v : Set _) ⊆ X v := by
    filter_upwards [hBL, S.eventually_cofinite_notMem] with v hv hvS
    cases v with
    | inl v =>
      change (D.liftedLevel (.inl v) : Set (D.localCocycle (.inl v)).Extension) ⊆
        ((F v).toSubgroup : Set (D.localCocycle (.inl v)).Extension)
      exact (congrArg (fun H : Subgroup (D.localCocycle (.inl v)).Extension =>
        (H : Set (D.localCocycle (.inl v)).Extension)) (hFL v hv)).ge
    | inr w => exact (hvS (hS w)).elim
  let C := RestrictedProduct.coordinateBox X (A := fun v => (D.liftedLevel v : Set _))
  have hC : IsOpen C := RestrictedProduct.isOpen_coordinateBox X hX hXL
  let N : Set T := Subtype.val ⁻¹' (D.coverMap '' C)
  have hN : N ∈ 𝓝 (1 : T) :=
    (((D.coverMap_isOpenQuotientMap hOpen).isOpenMap _ hC).preimage continuous_subtype_val).mem_nhds
      ⟨1, hX1, D.coverMap.map_one⟩
  let Y : ∀ v : V, Subgroup (D.localCocycle v).Extension
    | .inl v => (F v).toSubgroup
    | .inr _ => ⊥
  let M := kpRestrictedLocalSubgroup D (fun v => Y v ⊓ kpLocalTorusPreimage D v)
  have hMT : M.map D.coverMap ≤ T :=
    kpAdelicLocalProduct_le_kpAdelicTorusPreimage D _ (fun _ => inf_le_right)
  let L : Subgroup T := (M.map D.coverMap).subgroupOf T
  refine ⟨L, ?_, ?_, N, hN, ?_⟩
  · rintro y ⟨x, hx, hxy⟩
    change D.coverMap x = y.val at hxy
    apply hWU
    change y.val ∈ W
    rw [← hxy]
    apply hBW
    intro v
    apply hXB
    cases v with
    | inl v => exact (hx (.inl v)).1
    | inr w =>
      have h : x (.inr w) = 1 := (hx (.inr w)).1
      rw [h]
      exact hJ1 w
  · rintro y ⟨x, hx, hxy⟩
    change D.coverMap x = y.val at hxy
    rw [← hxy, infinite_coverMap_eq_one_iff D x]
    intro w
    have h : x (.inr w) = 1 := (hx (.inr w)).1
    rw [h]
    rfl
  · rintro y ⟨x, hx, hxy⟩
    have hxT (v : V) : x v ∈ kpLocalTorusPreimage D v := by
      have h := (mem_kpAdelicTorusPreimage_iff D _).mp y.property v
      rwa [← hxy, D.coverMap_right_apply] at h
    have hxP (w : NumberField.InfinitePlace K) :
        x (.inr w) ∈ kpLocalPowerCenterPreimage D c (.inr w) :=
      hJP w _ (hx (.inr w)) (hxT (.inr w))
    refine ⟨?_, ?_⟩
    · intro hy
      rw [← hxy, infinite_coverMap_eq_one_iff D x] at hy
      refine ⟨x, ?_, hxy⟩
      intro v
      refine ⟨?_, hxT v⟩
      cases v with
      | inl v => exact hx (.inl v)
      | inr w => exact hJinj w (hx (.inr w)) (hJ1 w) (hy w)
    · let infPart : D.RestrictedLocalCovers :=
        ⟨(fun | .inl _ => 1 | .inr w => x (.inr w)),
          S.eventually_cofinite_notMem.mono fun v hv => by
            cases v with
            | inl _ => exact Subgroup.one_mem _
            | inr w => exact (hv (hS w)).elim⟩
      have hP : D.coverMap infPart ∈ kpPowerCenterPreimage D c := by
        apply coverMap_mem_kpPowerCenterPreimage_of_finite_support D c S
        · intro v
          cases v with
          | inl _ => exact Subgroup.one_mem _
          | inr w => exact hxP w
        · intro v hv
          cases v with
          | inl _ => rfl
          | inr w => exact (hv (hS w)).elim
      let finPart := infPart⁻¹ * x
      have hfinPart : finPart ∈ M := by
        intro v
        cases v with
        | inl v =>
          change (1 : (D.localCocycle (.inl v)).Extension)⁻¹ * x (.inl v) ∈ _
          rw [inv_one, one_mul]
          exact ⟨hx (.inl v), hxT (.inl v)⟩
        | inr w =>
          change (x (.inr w))⁻¹ * x (.inr w) ∈ _
          rw [inv_mul_cancel]
          exact Subgroup.one_mem _
      have hfinMap : D.coverMap finPart ∈ M.map D.coverMap := ⟨finPart, hfinPart, rfl⟩
      refine ⟨⟨D.coverMap infPart, kpPowerCenterPreimage_le_kpAdelicTorusPreimage D c hP⟩, hP,
        ⟨D.coverMap finPart, hMT hfinMap⟩, hfinMap, ?_⟩
      apply Subtype.ext
      change y.val = D.coverMap infPart * D.coverMap finPart
      rw [← hxy, ← map_mul, show infPart * finPart = x from mul_inv_cancel_left infPart x]

end Topology

end Langlands.KazhdanPatterson
