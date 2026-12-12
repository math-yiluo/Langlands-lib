import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationGenuineCharacter
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussKubotaLevel
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerExtensionProof

/-! # A unitary genuine character for the rank-two Gauss comparison -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open Filter KTheory Langlands.Global WeilHilbertSymbol
open KPRankTwoWhittakerExtension
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)

local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "M" => kpPowerCenterPreimage D 0
local notation "dK" => GroupScheme.GeneralLinear.diagonalMatrixUnits K
local notation "B" => kpPowerBoxProduct C.hc C.ρ C.hJ C.split C.split_right C.hcoeff

private theorem rational_coordinate_pow_mem_powerBox (i : Fin 2) (a : Kˣ) :
    (C.rationalLift (kpCoordinateDiagonal i a)) ^ n ∈ B := by
  obtain ⟨f, hf⟩ := (D).coverMap_surjective (C.rationalLift (kpCoordinateDiagonal i a))
  refine ⟨f ^ n, fun v => ?_, by rw [map_pow, hf]⟩
  let α := Units.map (algebraMap K (F v)).toMonoidHom a
  have hp : projection ((D).localCocycle v) (f v) = kpCoordinateDiagonal i α := by
    change (f v).right = _
    rw [← (D).coverMap_right_apply, hf, kpCoordinateDiagonal_apply, rationalLift,
      kpNumberFieldAdelicRationalLift_diagonal_right, kpCoordinateDiagonal_apply]
    change GroupScheme.GeneralLinear.diagonalMatrixUnits (F v) _ =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (F v) _
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp [α]
    · simp [Pi.mulSingle_eq_of_ne h]
  change (f v) ^ n ∈ _
  rw [C.pow_eq_coordinateDiagonalLift v i α (f v) hp]
  let b : Fin 2 → (F v)ˣ := Pi.mulSingle i α
  refine (mem_kpLocalBoxSubgroup_iff C.hc C.ρ C.hJ C.split C.split_right C.hcoeff
    v _ _ _).mpr ⟨?_, b ^ n, ⟨b, rfl⟩, ?_⟩
  · let e := kpNumberFieldLocalBruhatEquiv hζ 0 C.hc C.ρ C.hJ C.split C.split_right v
    change (e (e.symm _)).left = 1
    rw [MulEquiv.apply_symm_apply]
    rfl
  · change projection ((D).localCocycle v) (C.coordinateDiagonalLift v i (α ^ n)) = _
    rw [C.projection_coordinateDiagonalLift, kpCoordinateDiagonal_apply]
    change GroupScheme.GeneralLinear.diagonalMatrixUnits (F v) _ =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (F v) _
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp [b]
    · simp [b, Pi.mulSingle_eq_of_ne h]

/-- In rank two at `c = 0`, a lifted rational diagonal in the power center belongs to the
adelic box of normalized power diagonals. -/
theorem rational_diagonal_mem_powerBox (t : Fin 2 → Kˣ) (ht : C.rationalLift (dK t) ∈ M) :
    C.rationalLift (dK t) ∈ B := by
  have hp := unitEmbedding_mem_of_rationalLift_mem C.hc C.ρ C.hJ C.split C.split_right C.hcoeff
    torusQuotientProjection_injective t ht
  obtain ⟨a, ha⟩ := (mem_torusScalarPowerSubgroup_two_zero_iff (n := n) _).mp hp
  have hroot (i : Fin 2) : t i ∈ (powMonoidHom n : Kˣ →* Kˣ).range :=
    mem_range_powMonoidHom_of_unitEmbedding_mem (NeZero.ne n) hζ ⟨a i, congrFun ha i⟩
  obtain ⟨b₀, hb₀⟩ := hroot 0
  obtain ⟨b₁, hb₁⟩ := hroot 1
  change b₀ ^ n = t 0 at hb₀
  change b₁ ^ n = t 1 at hb₁
  have he : dK t = kpCoordinateDiagonal 0 b₀ ^ n * kpCoordinateDiagonal 1 b₁ ^ n := by
    rw [← map_pow, ← map_pow, kpCoordinateDiagonal_apply, kpCoordinateDiagonal_apply, ← map_mul]
    congr 1
    funext i
    fin_cases i
    · simpa using hb₀.symm
    · simpa using hb₁.symm
  rw [he, map_mul, map_pow, map_pow]
  exact (B).mul_mem (C.rational_coordinate_pow_mem_powerBox 0 b₀)
    (C.rational_coordinate_pow_mem_powerBox 1 b₁)

/-- The tame integral splitting has open image in the given local cover topology. -/
theorem isOpen_liftedLevel_of_tame (v : FinitePlace K)
    (hv : (Sum.inl v : V) ∈ kpNumberFieldTamePlaces (K := K) n) :
    @IsOpen _ (C.localTopology (.inl v)) ((D).liftedLevel (.inl v) : Set _) := by
  let L := adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2 (.inl v)
  let O := kpNumberFieldIntegralRings (K := K) (.inl v)
  have hL : IsOpen (L : Set (GeneralLinear 2 (F (.inl v)))) := by
    simpa [L, adelicTameLinearLevel, hv, O] using
      GeneralLinearGroup.isOpen_integralSubgroup (Fin 2) O
        (isOpen_kpNumberFieldIntegralRings (.inl v))
  let A : OpenSubgroup (GeneralLinear 2 (F (.inl v))) := ⟨L, hL⟩
  let σ := (D).localCocycle (.inl v)
  have he := kpFinitePlace_powerMapOpenAtOne (n := n) (r := 2) v
  have hk := σ.ker_projection_pow n (coefficient_pow_eq_one (K := K) (n := n))
  let E := LocalSplitData.ofPowerMapOpenAtOne he σ.ker_projection_le_center hk
    A ((D).levelLift (.inl v)) (fun _ => rfl)
  have ht : E.topology = C.localTopology (.inl v) :=
    (LocalSplitData.topology_eq_of_powerMapOpenAtOne he σ.ker_projection_le_center
      hk E (C.finitePlaceOpenSplitting v)).trans (C.finitePlaceOpenSplitting_topology v)
  exact ht ▸ (@IsClopen.isOpen _ E.topology _ E.isClopen_range_lift :
    @IsOpen _ E.topology ((D).liftedLevel (.inl v) : Set _))

open Classical in
private def gaussBoxPlaces (S : Finset (FinitePlace K)) : Finset V :=
  S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (Finset.univ : Finset (InfinitePlace K)).map
    ⟨Sum.inr, Sum.inr_injective⟩

private theorem mem_gaussBoxPlaces_inl (S : Finset (FinitePlace K)) (v : FinitePlace K) :
    (Sum.inl v : V) ∈ gaussBoxPlaces S ↔ v ∈ S := by
  classical
  simp [gaussBoxPlaces]

private theorem mem_gaussBoxPlaces_inr (S : Finset (FinitePlace K)) (v : InfinitePlace K) :
    (Sum.inr v : V) ∈ gaussBoxPlaces S := by
  classical
  simp [gaussBoxPlaces]

/-- The box of integral power diagonals at the places of `S` and at infinity, with the
full lifted levels at the other places. -/
def gaussTameBox (S : Finset (FinitePlace K)) : Subgroup (D).cocycle.Extension :=
  kpExceptionalBoxProduct C.hc C.ρ C.hJ C.split C.split_right C.hcoeff (gaussBoxPlaces S) ∅

/-- A unitary genuine Eisenstein character trivial on the traces of the power box and
the Gauss box in the power center. -/
theorem exists_gaussUnitaryGenuineCharacter (S : Finset (FinitePlace K))
    (hS : ∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) :
    letI := C.localTopology
    ∃ κ : M →* ℂˣ, IsKPEisensteinCharacter D 0 C.rationalLift ε κ ∧
      (∀ m, ‖(κ m : ℂ)‖ = 1) ∧
      ∀ m : M, m.val ∈ B ∨ m.val ∈ C.gaussTameBox S → κ m = 1 := by
  classical
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ : CommGroup M := kpPowerCenterCommGroup (c := 0)
    C.hc C.ρ C.hJ C.split C.split_right C.hcoeff
  let S₀ := gaussBoxPlaces S
  have hg (v : V) (hv : v ∉ S₀) : v ∈ kpNumberFieldTamePlaces (K := K) n ∧
      IsOpen ((D).liftedLevel v : Set ((D).localCocycle v).Extension) := by
    cases v with
    | inl v =>
      have hv' := hS v (fun hin => hv ((mem_gaussBoxPlaces_inl S v).mpr hin))
      exact ⟨hv', C.isOpen_liftedLevel_of_tame v hv'⟩
    | inr v => exact (hv (mem_gaussBoxPlaces_inr S v)).elim
  let W := (C.gaussTameBox S).subgroupOf M
  let N := W ⊔ (B).subgroupOf M
  let ι : rootsOfUnity n K →* M := (inl (D).cocycle).codRestrict M (inl_mem_kpPowerCenterPreimage D 0)
  let f := (QuotientGroup.mk' N).comp ι
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro a ha
    obtain ⟨w, hw, x, hx, hwx⟩ := Subgroup.mem_sup.mp
      ((QuotientGroup.eq_one_iff (ι a)).mp ha)
    exact eq_one_of_inl_eq_mul C.hc C.ρ C.hJ C.split C.split_right C.hcoeff S₀ ∅
      (fun v hv => (hg v hv).1) (Subgroup.mem_subgroupOf.mp hw)
      (Subgroup.mem_subgroupOf.mp hx) (congrArg Subtype.val hwx.symm)
  obtain ⟨η, hη⟩ := Langlands.Topology.exists_complex_character_extension f hf ε
  let κ : M →* ℂˣ := (complexUnitsNormalize.comp η).comp (QuotientGroup.mk' N)
  have hkill (m : M) (hm : m ∈ N) : κ m = 1 := by
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).mpr hm,
      map_one]
  refine ⟨κ, ⟨?_, fun a => ?_, fun t m hm => ?_⟩, fun m => norm_complexUnitsNormalize _,
    fun m hm => hkill m (hm.elim (fun h => Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mpr h))
      (fun h => Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.mpr h)))⟩
  · let _ := (D).adelicTopology
    let _ := (D).adelic_isTopologicalGroup C.isOpen_liftedLevel
    have hbox := isOpen_kpExceptionalBoxProduct C.hc C.ρ C.hJ C.split C.split_right C.hcoeff
      C.isOpen_liftedLevel C.isLocalHomeomorph_projection S₀ ∅ (fun v hv => (hg v hv).2)
    have hι : Continuous (fun x : M => (⟨x.1, kpPowerCenterPreimage_le_kpAdelicTorusPreimage D 0
        x.2⟩ : kpAdelicTorusPreimage D)) :=
      continuous_subtype_val.subtype_mk _
    have hW : IsOpen (W : Set M) := hbox.preimage hι
    refine Langlands.Topology.continuous_monoidHom_of_open_subgroup W hW κ ?_
    rw [show κ.comp W.subtype = 1 from
      MonoidHom.ext fun m => hkill _ (Subgroup.mem_sup_left m.2)]
    exact continuous_const
  · change complexUnitsNormalize (η (f a)) = ε a
    rw [show η (f a) = ε a from DFunLike.congr_fun hη a]
    apply complexUnitsNormalize_of_norm_eq_one
    refine Complex.norm_eq_one_of_pow_eq_one ?_ (NeZero.ne n)
    rw [← Units.val_pow_eq_pow_val, ← map_pow, coefficient_pow_eq_one, map_one, Units.val_one]
  · refine hkill m (Subgroup.mem_sup_right ?_)
    change m.val ∈ B
    rw [hm]
    exact C.rational_diagonal_mem_powerBox t (hm ▸ m.property)

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
