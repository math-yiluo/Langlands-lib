import Langlands.Covering.KazhdanPatterson.KPTemperedSpectra
import Langlands.Covering.KazhdanPatterson.KPTemperedSplit
import Langlands.Covering.KazhdanPatterson.KPJacquetPowerComparison
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviTensorDecomposition
import Langlands.Covering.KazhdanPatterson.RefinedCoveredInnerScalar

/-! # Transporting a block eigenvalue to the relative Jacquet module -/

noncomputable section

namespace Langlands.KazhdanPatterson.TemperedSummand

open GeneralLinear (BlockShape scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open Module.End

attribute [local instance] trivialCoefficientAction

private theorem eigenvalue_of_powers {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (θ : Representation ℂ G W)
    {k d : ℕ} (hd : d ≠ 0)
    (e : (Clifford.piRepresentation fun _ : Fin k => ρ).Equiv
      (Clifford.piRepresentation fun _ : Fin d => θ)) (x : G) (t : ℂ)
    (ht : HasEigenvalue (θ x) t) : HasEigenvalue (ρ x) t := by
  obtain ⟨w, hw⟩ := ht.exists_hasEigenvector
  let v : Fin d → W := fun _ => w
  have hv : v ≠ 0 := fun h => hw.2 (congrFun h ⟨0, Nat.pos_of_ne_zero hd⟩)
  have he : Clifford.piRepresentation (fun _ : Fin d => θ) x v = t • v :=
    funext fun _ => hw.apply_eq_smul
  let u := e.symm.toLinearEquiv v
  have hu : u ≠ 0 := fun h => hv (e.symm.toLinearEquiv.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  have hact : Clifford.piRepresentation (fun _ : Fin k => ρ) x u = t • u :=
    (e.symm.toIntertwiningMap.isIntertwining _ _ x v).symm.trans
      ((congrArg e.symm.toLinearEquiv he).trans (map_smul _ _ _))
  exact hasEigenvalue_of_hasEigenvector (x := u i) ⟨mem_eigenspace_iff.mpr (congrFun hact i), hi⟩

private theorem eigenvalue_external_single {k : ℕ} {G V : Fin k → Type} [∀ i, Group (G i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (G i) (V i)) (x : ∀ i, G i) (i : Fin k) (t : ℂ)
    (ht : HasEigenvalue (ρ i (x i)) t) (hx : ∀ j, j ≠ i → x j = 1)
    (hnz : ∀ j, j ≠ i → Nontrivial (V j)) : HasEigenvalue (FiniteTensor.external ρ x) t := by
  obtain ⟨w, hw⟩ := ht.exists_hasEigenvector
  have h (j : Fin k) : ∃ v : V j, v ≠ 0 ∧ ρ j (x j) v = (if j = i then t else 1) • v := by
    by_cases hj : j = i
    · subst j
      exact ⟨w, hw.2, by simpa using hw.apply_eq_smul⟩
    · have := hnz j hj
      obtain ⟨v, hv⟩ := exists_ne (0 : V j)
      exact ⟨v, hv, by simp [hx j hj, hj]⟩
  choose v hv he using h
  refine hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr ?_, TensorDecomposition.tprod_ne_zero v hv⟩
  rw [FiniteTensor.external_tprod]
  have hact : (fun j => ρ j (x j) (v j)) = Function.update v i (t • v i) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [he]
    · simp [he, hj]
  rw [hact, MultilinearMap.map_update_smul, Function.update_eq_self]

set_option quotPrecheck false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "κ" => fun i => K (B.size i)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "M" => Subgroup.pi Set.univ Mᵢ
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf M
local notation "C" => B.flatten S

variable (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length, letI := (D (B.size i)).topology
      GenuineSmoothRep.{0, 0, 0} (inl ((K (B.size i)).pointwiseMul (determinantTwist H c))) ε)
  (τ : letI := (D r).topology
    GenuineSmoothRep.{0, 0, 0}
      (leviPreimageCoefficientInclusion B ((K r).pointwiseMul (determinantTwist H c))) ε)
local notation "φ" => fineLeviPowerMap B S K H c m hB
local notation "Yᵢ" => fun i =>
  ((kpNormalizedJacquet ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)).obj
local notation "X" => ((refinedCoveredFineJacquetFunctor B S σ (D r) hn).obj τ.obj).representation
local notation "Y" => (FiniteTensor.external (fun i => ((Yᵢ) i).representation)).comp
  (FiniteTensor.productSubgroupCoordinates Mᵢ)

variable (hG : ∀ (s : ℕ) (t v : Fin s → Fˣ),
    (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
  (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
  (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
  (hτ : IsGenuineMetaplecticTensorProduct B n ((K r).pointwiseMul (determinantTwist H c)) hn (D r) ε (fun i => K (B.size i)) H c m (fun a : rootsOfUnity n F => Subtype.ext a.property)
    (fun i => D (B.size i)) hB π ω τ)

set_option maxHeartbeats 2000000 in
include hG hskew hrad hπ hτ in
private theorem transport_eigenvalue (hr : 0 < r) (i : Fin B.length) (q : Q) (t : ℂ)
    (ht : letI := (D (B.size i)).topology
      HasEigenvalue (((Yᵢ) i).representation (FiniteTensor.productSubgroupCoordinates Mᵢ q.val i)) t)
    (hq : ∀ j, j ≠ i → FiniteTensor.productSubgroupCoordinates Mᵢ q.val j = 1)
    (hnz : ∀ j, j ≠ i → letI := (D (B.size j)).topology; Nontrivial ((Yᵢ) j)) :
    letI := (D r).topology
    HasEigenvalue ((X) ((φ) q)) t := by
  let := (D r).topology
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  obtain ⟨k, hk, hsq, he⟩ := exists_piRepresentation_equiv_coarseLeviPowerMap
    K H c B m hB hn ε D hG hskew hrad π ω τ hr hπ hτ
  let d := (coveredLeviAmbientCenter B σ ⊔ coveredLeviPowerSubgroup B n σ).index
  have hd : d ≠ 0 := by
    intro h
    unfold d at h
    rw [h, zero_mul] at hsq
    exact Nat.mul_ne_zero hk.ne' hk.ne' hsq
  let e := jacquetPowerEquiv B S K hn H c ε D m hB π τ k d he.some
  exact eigenvalue_of_powers ((X).comp φ) ((Y).comp (Q).subtype) hd e q t
    (eigenvalue_external_single (fun j => ((Yᵢ) j).representation)
      (FiniteTensor.productSubgroupCoordinates Mᵢ q.val) i t ht hq hnz)

local notation "ϖ" => (LocalFieldData.ofInstances F).uniformizerUnit

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem singleton_embedding (l : Fin B.length) (u : Fˣ) :
    B.blockScalarLevi F (fun k => if k = l then u else 1) =
      leviBlockInclusion B l (Matrix.GeneralLinearGroup.scalar _ u) := by
  funext k
  change GeneralLinear.scalar (if k = l then u else 1) = _
  by_cases hk : k = l
  · subst k
    simp only [ite_true, leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  · simp only [ite_eq_right hk, map_one, leviBlockInclusion, MonoidHom.mulSingle_apply,
      Pi.mulSingle_eq_of_ne hk]

set_option maxHeartbeats 3000000 in
include hG hskew hrad hπ hτ in
/-- The eigenvalue on the prefix of one block occurs at the corresponding singleton
of the flattened Levi. -/
theorem prefix_eigenvalue (hr : 0 < r) (i : Fin B.length) (h₂ : (S i).length = 2)
    (t : ℂ) (ht : letI := (D (B.size i)).topology
      HasEigenvalue (((Yᵢ) i).representation
        (kpLeviPrefixUniformizerPower ((G) (B.size i)) (S i) 1)) t)
    (hnz : ∀ j, j ≠ i → letI := (D (B.size j)).topology; Nontrivial ((Yᵢ) j)) :
    letI := (D r).topology
    ∃ x : Subgroup.center (leviPreimage C σ),
      projection σ x.val.val = (C).blockScalar F
        (fun k => if k = B.flattenBlockEquiv S ⟨i, ⟨0, by rw [h₂]; decide⟩⟩ then ϖ ^ n else 1) ∧
      HasEigenvalue ((X) x.val) t := by
  let := (D r).topology
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let a := kpPrefixUniformizerBlocks (F := F) (S i) 1
  let z : leviPreimage (S i) ((G) (B.size i)) := ⟨sectionMap _ ((S i).leviEmbedding F a), a, rfl⟩
  let y := z ^ n
  let w : ∀ j, ((G) (B.size j)).Extension := Pi.mulSingle i y.val
  have hwM : w ∈ M := by
    intro j _
    by_cases hj : j = i
    · subst j
      rw [show w i = y.val from Pi.mulSingle_eq_same _ _]
      exact y.property
    · rw [show w j = 1 from Pi.mulSingle_eq_of_ne hj _]
      exact Subgroup.one_mem _
  have hwQ : w ∈ blockCoverPowerSubgroup B n κ H c := by
    rw [mem_blockCoverPowerSubgroup_iff]
    intro j
    by_cases hj : j = i
    · subst j
      rw [show w i = y.val from Pi.mulSingle_eq_same _ _]
      change projection _ y.val ∈ determinantPowerSubgroup n (B.size i) F
      rw [mem_determinantPowerSubgroup]
      refine ⟨determinant (projection _ z.val), ?_⟩
      change _ = determinant (projection _ (z.val ^ n))
      rw [map_pow, map_pow]
    · rw [show w j = 1 from Pi.mulSingle_eq_of_ne hj _]
      exact Subgroup.one_mem _
  let q : Q := ⟨⟨w, hwM⟩, hwQ⟩
  have hev : HasEigenvalue ((X) ((φ) q)) t := by
    apply transport_eigenvalue B S K hn H c ε D m hB π τ hG hskew hrad ω hπ hτ hr i q t _ _ hnz
    · rw [show FiniteTensor.productSubgroupCoordinates Mᵢ q.val i = y from
        Subtype.ext (show w i = y.val from Pi.mulSingle_eq_same _ _)]
      exact ht
    · intro j hj
      exact Subtype.ext (show w j = 1 from Pi.mulSingle_eq_of_ne hj _)
  let j : Fin (S i).length := ⟨0, by rw [h₂]; decide⟩
  let k := B.flattenBlockEquiv S ⟨i, j⟩
  let b : Fin (C).length → Fˣ := fun l => if l = k then ϖ else 1
  let z' := coveredLeviBlockInclusion B σ κ H c m i z.val
  have hz' : projection σ z'.val = (C).blockScalar F b := by
    change B.leviEmbedding F (leviBlockInclusion B i ((S i).leviEmbedding F a)) =
      (C).leviEmbedding F ((C).blockScalarLevi F b)
    have ha : a = (S i).blockScalarLevi F (fun l => if l = j then ϖ else 1) := by
      funext l
      change GeneralLinear.scalar (if l.val < 1 then ϖ else 1) =
        GeneralLinear.scalar (if l = j then ϖ else 1)
      simp only [show l.val < 1 ↔ l = j by rw [Fin.ext_iff]; change _ ↔ l.val = 0; omega]
    rw [ha, singleton_embedding, singleton_embedding (C) k ϖ]
    exact flatten_leviEmbedding_blockScalar B S i j ϖ
  let x : leviPreimage C σ := ⟨z'.val, (C).blockScalarLevi F b, hz'.symm⟩
  have he : (φ) q = x ^ n := by
    apply Subtype.ext
    rw [fineLeviPowerMap_apply]
    change (blockCoverLift B κ H c σ m (Pi.mulSingle i (z.val ^ n))).val = z'.val ^ n
    rw [blockCoverLift_mulSingle, map_pow, Subgroup.coe_pow]
  have hx : x ^ n ∈ Subgroup.center (leviPreimage C σ) := by
    apply pow_mem_center_of_coveredLeviBlockProjection_mem_center σ C x
    have hb : coveredLeviBlockProjection C σ x = (C).blockScalarLevi F b := by
      apply (C).leviEmbedding_injective F
      rw [leviEmbedding_coveredLeviBlockProjection]
      exact hz'
    rw [hb, Subgroup.mem_center_iff]
    exact fun g => ((C).blockScalarLevi_commute F b g).symm
  rw [he] at hev
  refine ⟨⟨x ^ n, hx⟩, ?_, hev⟩
  change projection σ (z'.val ^ n) = _
  rw [map_pow, hz', ← map_pow]
  congr 1
  funext l
  change (if l = k then ϖ else 1) ^ n = if l = k then ϖ ^ n else 1
  split <;> simp

open CuspidalSupport.LeviAdmissibility (oneBlock)
open MeasureTheory

set_option maxHeartbeats 2000000 in
include hG hskew hrad hπ hτ in
/-- Maximality excludes every non-strict block exponent. -/
theorem strict_of_maximal (hr : 0 < r) (P : KPGenuineSmoothRep.{0, 0} σ (D r).topology ε)
    (hi : letI := (D r).topology; P.obj.IsIrreducible)
    (ht : letI := (D r).topology
      let U := (σ).Extension ⧸ Subgroup.center (σ).Extension
      letI : MeasurableSpace U := borel U
      ∀ (μ : Measure U) [μ.IsHaarMeasure], IsTemperedModCenter P.obj.representation μ)
    (hq : letI := (D r).topology; τ.obj.IsQuotient ((kpNormalizedJacquet σ (D r) hn ε B).obj P).obj)
    (hu : letI := (D r).topology; UnitBlocks σ B τ.obj.representation)
    (hmax : ∀ L : BlockShape r, HasUnitQuotient σ (D r) hn ε P L → L.length ≤ B.length)
    (i : Fin B.length) :
    HasStrictKPMaximalJacquetSpectra ((G) (B.size i)) (D (B.size i)) hn ε (π i) := by
  let := (D r).topology
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  by_contra h
  obtain ⟨j, t, ht₁, ht₂⟩ := exists_bad_cut _ _ hn ε (π i) (hπ i) h
  let R : BlockRefinement B := Function.update (fun l => oneBlock (B.size l) (B.positive l)) i
    (kpMaximalJacquetShape (B.size i) j)
  have he : R i = kpMaximalJacquetShape (B.size i) j := Function.update_self ..
  have he' (l) (hl : l ≠ i) : R l = oneBlock (B.size l) (B.positive l) := Function.update_of_ne hl ..
  have h₂ : (R i).length = 2 := by rw [he]; rfl
  have h₁ (l) (hl : l ≠ i) : (R l).length = 1 := by rw [he' l hl]; rfl
  apply (length_lt_flatten_of_split B R i h₂ h₁).not_ge
  apply hmax
  obtain ⟨x, hx, hv⟩ := prefix_eigenvalue B R K hn H c ε D m hB π τ hG hskew hrad ω hπ hτ hr i h₂ t
    (by rw [← he] at ht₂; exact ht₂) (by
      intro l hl
      dsimp only
      rw [he' l hl]
      obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero _
        (oneBlock_irreducible hn ε (B.positive l) (K (B.size l)) H c (D (B.size l)) (π l) (hπ l))
      exact nontrivial_of_ne v 0 hv)
  exact hasUnitQuotient_of_split B R i h₂ h₁ σ (D r) hn ε P τ hr hi ht hq hu x hx t ht₁ hv

end Langlands.KazhdanPatterson.TemperedSummand
