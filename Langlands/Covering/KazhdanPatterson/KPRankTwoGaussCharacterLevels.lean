import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussKubotaLevel
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerExtensionProof
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Topology.Nonarchimedean.Subgroup

/-! # Triviality on deep Kubota levels -/

noncomputable section

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open Filter KTheory Langlands.Global WeilHilbertSymbol
open GlobalClassFieldTheory.Reciprocity
open KPRankTwoWhittakerExtension
open NormalizedTwoCocycle.Extension (projection)
open GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)

local notation "D" => C.datum
local notation "M" => kpPowerCenterPreimage D 0
local notation "V" => KTheory.NumberFieldPlace K

set_option quotPrecheck false
local notation "F[" v "]" => placeCompletion K (.inl v)
local notation "F₀[" v "]" => (NumberField.HeightOneSpectrum.adicAbv K v).Completion
local notation "O[" v "]" => kpNumberFieldIntegralRings (K := K) (.inl v)
local notation "E[" v "]" => ((D).localCocycle (.inl v)).Extension
local notation "π[" v "]" => projection ((D).localCocycle (.inl v))

private theorem mem_localPowerTorus_of_localEmbedding [DecidableEq V]
    (v : V) (z : ((D).localCocycle v).Extension)
    (hz : (D).localEmbedding v z ∈ M) : z ∈ localPowerTorus D v := by
  have h := mem_localPowerTorus_of_mem D _ hz (RestrictedProduct.mulSingle (D).liftedLevel v z)
    rfl v
  simpa only [RestrictedProduct.mulSingle_eq_same] using h

private theorem exists_openSubgroup_trivial_on_powerTorus [DecidableEq V]
    (ω : M →* ℂˣ)
    (hω : letI := C.localTopology; letI := (D).adelicTopology; Continuous ω)
    (v : FinitePlace K) :
    letI := C.localTopology
    ∃ U : OpenSubgroup E[v], ∀ z ∈ U, ∀ h : (D).localEmbedding (.inl v) z ∈ M,
      ω ⟨(D).localEmbedding (.inl v) z, h⟩ = 1 := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ := (D).adelicTopology
  let P := localPowerTorus D (.inl v)
  let ι : P →* M := (((D).localEmbedding (.inl v)).comp P.subtype).codRestrict M
    (fun z => localEmbedding_mem_kpPowerCenterPreimage D (.inl v) z z.property)
  have hι : Continuous ι :=
    (((D).continuous_localEmbedding C.isOpen_liftedLevel (.inl v)).comp
      continuous_subtype_val).subtype_mk _
  let : NonarchimedeanGroup E[v] :=
    ⟨fun _ hN => kpFiniteCover_exists_openSubgroup_subset D v (C.isLocalHomeomorph_projection _) hN⟩
  let χ := ω.comp ι
  have hker := Langlands.isOpen_ker_of_continuous_complex_character χ (hω.comp hι)
  obtain ⟨N, hN, htrace⟩ := isOpen_induced_iff.mp hker
  have hN1 : (1 : E[v]) ∈ N := by
    change (1 : P) ∈ Subtype.val ⁻¹' N
    rw [htrace]
    exact χ.ker.one_mem
  obtain ⟨U, hU⟩ := kpFiniteCover_exists_openSubgroup_subset D v
    (C.isLocalHomeomorph_projection _) (hN.mem_nhds hN1)
  refine ⟨U, fun z hz h => ?_⟩
  let p : P := ⟨z, C.mem_localPowerTorus_of_localEmbedding _ z h⟩
  have hp : p ∈ Subtype.val ⁻¹' N := hU hz
  rw [htrace] at hp
  exact hp

private theorem eventually_exists_coordinatePower_lift (v : FinitePlace K)
    (U : @OpenSubgroup E[v] _ (C.localTopology (.inl v))) :
    ∀ᶠ x in 𝓝 (0 : F[v]), ∃ a : (F[v])ˣ, (a : F[v]) ^ n = 1 + x ∧
      ∀ i : Fin 2, ∃ z ∈ U, π[v] z = kpCoordinateDiagonal i a := by
  let _ := C.localTopology
  have hproj := (C.isLocalHomeomorph_projection (.inl v)).isOpenMap
    (U : Set E[v]) U.isOpen
  have hproj1 : (1 : GeneralLinear 2 (F[v])) ∈ π[v] '' (U : Set E[v]) :=
    ⟨1, U.one_mem, map_one _⟩
  have hnear (i : Fin 2) := ((continuous_kpCoordinateDiagonal (F := F[v]) i).tendsto'
    1 1 (map_one _)) (hproj.mem_nhds hproj1)
  let A : Set (F[v])ˣ := {a | ∀ i : Fin 2, ∃ z ∈ U, π[v] z = kpCoordinateDiagonal i a}
  have hA : A ∈ 𝓝 (1 : (F[v])ˣ) := Filter.eventually_all.mpr hnear
  have hn : (n : F₀[v]) ≠ 0 := by
    rw [← map_natCast (algebraMap K (F₀[v]))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hpowMap := powerMapOpenAtOne_units (F := F₀[v]) (R := F₀[v]) n hn
  change Filter.map (fun a : (F[v])ˣ => a ^ n) (𝓝 1) = 𝓝 1 at hpowMap
  have hpow : (fun a : (F[v])ˣ => a ^ n) '' A ∈ 𝓝 (1 : (F[v])ˣ) := by
    rw [← hpowMap]
    exact image_mem_map hA
  have hvalMap := (Units.isOpenEmbedding_val (R := F₀[v])).map_nhds_eq (1 : (F₀[v])ˣ)
  change Filter.map (Units.val : (F[v])ˣ → F[v]) (𝓝 1) = 𝓝 (1 : F[v]) at hvalMap
  have hval : Units.val '' ((fun a : (F[v])ˣ => a ^ n) '' A) ∈ 𝓝 (1 : F[v]) := by
    rw [← hvalMap]
    exact image_mem_map hpow
  have hshift : Tendsto (fun x : F[v] => 1 + x) (𝓝 0) (𝓝 1) :=
    (continuous_const.add continuous_id).tendsto' 0 1 (add_zero 1)
  filter_upwards [hshift hval] with x hx
  obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ := hx
  exact ⟨a, (Units.val_pow_eq_pow_val a n).symm.trans hax, ha⟩

/-- Triviality on the intersection of the adelic power center with the
    embedded split level at a place of `S`. -/
def IsTrivialOnWhittakerSplitAt (ω : M →* ℂˣ) {S : Finset (FinitePlace K)}
    (L : KPRankTwoWhittakerLevels D S) (v : {v : FinitePlace K // v ∈ S}) : Prop :=
  letI := Classical.decEq V
  ∀ z ∈ (L.splitAt v).range, ∀ h : (D).localEmbedding (.inl v.val) z ∈ M,
    ω ⟨(D).localEmbedding (.inl v.val) z, h⟩ = 1

/-- At the places of `S`, every sufficiently deep Kubota level is killed on its
    intersection with the power center by a given continuous character. -/
theorem exists_trivialOnKubotaLevel_depth
    (ω : M →* ℂˣ)
    (hω : letI := C.localTopology; letI := (D).adelicTopology; Continuous ω) :
    ∃ m : FinitePlace K → ℕ, ∀ {S : Finset (FinitePlace K)}
      (L : KPRankTwoWhittakerLevels D S) {u : ∀ v : FinitePlace K, Multiplicative (F[v]) →* E[v]}
      {w : ∀ v : FinitePlace K, E[v]}, IsKPRankTwoKubotaLevel D L u w →
      ∀ (v : {v : FinitePlace K // v ∈ S}) (e : ℕ), m v.val ≤ e →
        L.idealAt v = kpRankTwoGaussLocalIdeal v.val e →
        C.IsTrivialOnWhittakerSplitAt ω L v := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let _ := C.localTopology
  choose U hU using C.exists_openSubgroup_trivial_on_powerTorus ω hω
  choose m hm using fun v => eventually_kpRankTwoGaussLocalIdeal_subset v
    (C.eventually_exists_coordinatePower_lift v (U v))
  refine ⟨m, fun L u w hKubota v e he hI z hz hzM => ?_⟩
  obtain ⟨γ, rfl⟩ := hz
  let z := L.splitAt v γ
  have hzM' : (D).localEmbedding (.inl v.val) z ∈ M := hzM
  obtain ⟨_, ⟨a, rfl⟩, hproj⟩ := C.mem_localPowerTorus_of_localEmbedding _ z hzM'
  change diagonalMatrixUnits (F[v.val]) (a ^ n) = π[v.val] z at hproj
  have hzγ : π[v.val] z = (γ : GeneralLinear 2 (F[v.val])) := L.projection_splitAt v γ
  have hentry := ((Conductor.mem_principalCongruenceSubgroup_iff (O[v.val]) 1
    (L.idealAt v) γ.val).mp γ.property).1
  have hcoordinate (i : Fin 2) : ∃ x ∈ L.idealAt v, (a i : F[v.val]) ^ n = 1 + x := by
    obtain ⟨x, hx, hr⟩ := hentry i i
    change (x : F[v.val]) = (γ : GeneralLinear 2 (F[v.val])) i i - _ at hr
    rw [← hzγ, ← hproj, diagonalMatrixUnits_val, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      Pi.pow_apply, Units.val_pow_eq_pow_val] at hr
    exact ⟨x, hx, by rw [hr]; ring⟩
  obtain ⟨x, hx, hax⟩ := hcoordinate 0
  obtain ⟨y, hy, hay⟩ := hcoordinate 1
  have hsmall (t : O[v.val]) (ht : t ∈ L.idealAt v) :
      ∃ b : (F[v.val])ˣ, (b : F[v.val]) ^ n = 1 + t ∧
        ∀ i : Fin 2, ∃ m ∈ U v.val, π[v.val] m = kpCoordinateDiagonal i b :=
    hm v.val e he t (hI ▸ ht)
  obtain ⟨α, hα, hαlift⟩ := hsmall x hx
  obtain ⟨β, hβ, hβlift⟩ := hsmall y hy
  obtain ⟨m₁, hm₁, hproj₁⟩ := hαlift 0
  obtain ⟨m₂, hm₂, hproj₂⟩ := hβlift 1
  have hαa : α ^ n = a 0 ^ n := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hα, hax])
  have hβa : β ^ n = a 1 ^ n := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hβ, hay])
  have hprod : π[v.val] (m₁ ^ n * m₂ ^ n) = π[v.val] z := by
    rw [map_mul, map_pow, map_pow, hproj₁, hproj₂, ← map_pow (kpCoordinateDiagonal 0),
      ← map_pow (kpCoordinateDiagonal 1), hαa, hβa, kpCoordinateDiagonal_apply,
      kpCoordinateDiagonal_apply, ← map_mul, ← hproj]
    congr 1
    funext i
    fin_cases i <;> simp
  obtain ⟨γ', hγ'⟩ := (hKubota v).2 α β x y hx hy hα hβ m₁ m₂
    (hproj₁.trans (kpCoordinateDiagonal_apply 0 α)) (hproj₂.trans (kpCoordinateDiagonal_apply 1 β))
  have hγ : γ' = γ := Subtype.ext (by
    rw [← L.projection_splitAt v γ', hγ', hprod, hzγ])
  have hz : z = m₁ ^ n * m₂ ^ n := (congrArg (L.splitAt v) hγ.symm).trans hγ'
  have hzU : z ∈ U v.val := by
    rw [hz]
    exact (U v.val).mul_mem ((U v.val).pow_mem hm₁ n) ((U v.val).pow_mem hm₂ n)
  exact hU v.val z hzU hzM'

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
