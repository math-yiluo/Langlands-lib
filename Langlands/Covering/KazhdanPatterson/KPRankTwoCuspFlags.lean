import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitHeightInterval

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.Global.ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "H" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "Δ" => simpleRelativeRoots i ν
local notation "S" => simpleFinset ν hG hi
local notation "H₀" => height hi hK hρ
local notation "B" => parabolicRationalImage (Standard.parabolicHom i ν ∅)
open Filter
open scoped TensorProduct

/-- Every rational conjugator taking the element into the minimal parabolic
already belongs to that parabolic. -/
def SingleRationalFlag (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (g₀ : AdelicGroupPoints F G) : Prop :=
  ∀ δ ∈ rationalSubgroup F G, δ * g₀ * δ⁻¹ ∈ parabolicRationalImage (Standard.parabolicHom i ν ∅) →
    δ ∈ parabolicRationalImage (Standard.parabolicHom i ν ∅)

include hν hG in
/-- Two sufficiently deep rational translates define the same minimal flag. -/
theorem exists_cuspFlag_bound (Y : V T) (hY : ∀ β ∈ Δ, 0 < eval T β Y) :
    ∃ c : ℝ, ∀ x : H, ∀ δ ∈ Γ, (∀ β ∈ Δ, c < eval T β (H₀ x)) →
      (∀ β ∈ Δ, c < eval T β (H₀ (δ * x))) → δ ∈ B := by
  obtain ⟨C, T₀, hC, hcov⟩ := iwasawaSiegelCovering F G T i ν hG hi hν K hK hρ
  obtain ⟨a, ha⟩ := iwasawaSiegelReduction F G T i ν hG hi hν K hK hρ C T₀ hC
  have hS : (S : Set (characterLattice T)) = Δ := coe_simpleFinset hG hi
  obtain ⟨t, ht⟩ := ((S).finite_toSet.image (fun β => a / eval T β Y)).bddAbove
  let U := (t + 1) • Y
  have hu (β) (hβ : β ∈ Δ) : a < eval T β U := by
    dsimp only [U]
    rw [map_smul, smul_eq_mul]
    exact (div_lt_iff₀ (hY β hβ)).mp (lt_of_le_of_lt (ht ⟨β, hS.symm ▸ hβ, rfl⟩) (by linarith))
  obtain ⟨c, hc⟩ := ((S).finite_toSet.image (fun β => max (eval T β U) (eval T β T₀))).bddAbove
  have hbempty : parabolicRationalImage (Standard.parabolicHom i ν ((∅ : Finset (characterLattice T)) : Set (characterLattice T))) = B :=
    congrArg (fun J => parabolicRationalImage (Standard.parabolicHom i ν J)) Finset.coe_empty
  have hmin (x : H) (hx : ∀ β ∈ Δ, c < eval T β (H₀ x)) :
      ∃ b ∈ B, ∃ z ∈ siegelSet hi hK hρ C S T₀, b * z = x ∧ ∀ β ∈ S, eval T β U < eval T β (H₀ z) := by
    have hh := hcov ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
    rw [hbempty] at hh
    obtain ⟨b, hb, z, hz, rfl⟩ := Set.mem_mul.mp (show x ∈ (B : Set H) * siegelSet hi hK hρ C ∅ T₀ from hh.symm ▸ Set.mem_univ x)
    rw [height_parabolicRationalImage_mul hi hK hρ hb] at hx
    have hh' (β) (hβ : β ∈ S) : eval T β U < eval T β (H₀ z) ∧ eval T β T₀ < eval T β (H₀ z) :=
      max_lt_iff.mp (lt_of_le_of_lt (hc ⟨β, hβ, rfl⟩) (hx β ((mem_simpleFinset hG hi).mp hβ)))
    exact ⟨b,hb,z,mem_siegelSet_of_mem_of_pos hG hi hν hK hρ C hC hz
      (fun β hβ _ => by rw [map_sub, sub_pos]; exact (hh' β hβ).2), rfl, fun β hβ => (hh' β hβ).1⟩
  refine ⟨c, fun x δ hδ hx hδx => ?_⟩
  obtain ⟨b,hb,z,hz,hbz,hdeep⟩ := hmin x hx
  obtain ⟨b',hb',y,hy,hby,_⟩ := hmin (δ * x) hδx
  let d := b'⁻¹ * (δ * b)
  have hd : d ∈ Γ := by
    obtain ⟨u, _, rfl⟩ := hb
    obtain ⟨v, _, rfl⟩ := hb'
    exact (Γ).mul_mem ((Γ).inv_mem v.property) ((Γ).mul_mem hδ u.property)
  have hdz : d * z = y := by dsimp only [d]; rw [mul_assoc, mul_assoc, hbz, ← hby, inv_mul_cancel_left]
  have hd' : d ∈ parabolicRationalImage (Standard.parabolicHom i ν (S : Set (characterLattice T))) := by
    rw [hS]; exact rationalSubgroup_le_parabolicRationalImage hG hi hν hd
  have h := ha U hu S (Finset.mem_powerset_self _) ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
    z d hd' hz (hdz.symm ▸ hy) fun β hβ _ => by rw [map_sub, sub_pos]; exact hdeep β hβ
  rw [hbempty] at h
  have he : δ = b' * d * b⁻¹ := by simp [d]
  rw [he]
  exact (B).mul_mem ((B).mul_mem hb' h) ((B).inv_mem hb)

variable (α : characterLattice T) (Y : V T)
local notation "E" => RealTorusSpace.eval T α
variable (hα : simpleRelativeRoots i ν = {α}) (hY : 0 < RealTorusSpace.eval T α Y)
local notation "z" => cutoffCoordinate hi hK hρ α Y
local notation "A" => HeightCutoff hi hK hρ α Y

include hα hY hG hν in
/-- On a compact range of conjugates of a single-flag element the whole rank-one
height cutoff eventually reduces to its standard inequality. -/
theorem eventually_heightCutoff_singleFlag {g₀ : H} (hg₀ : g₀ ∈ Γ) (hu : SingleRationalFlag i ν g₀)
    {D : Set H} (hD : IsCompact D) :
    ∀ᶠ r : ℝ in atTop, ∀ x : H, x⁻¹ * g₀ * x ∈ D → (x ∈ A r ↔ z x ≤ r) := by
  obtain ⟨c,hc⟩ := exists_cuspFlag_bound hG hi hν hK hρ Y (by simpa [hα] using hY)
  obtain ⟨b,hb⟩ := (hK.isCompact.mul hD).bddBelow_image (continuous_cutoffCoordinate hi hK hρ α Y).continuousOn
  have hd (x : H) (hx : c / E Y < z x) : ∀ β ∈ Δ, c < eval T β (H₀ x) := by
    simpa only [hα, Set.forall_mem_singleton] using (div_lt_div_iff_of_pos_right hY).mp hx
  filter_upwards [eventually_ge_atTop (c / E Y), eventually_ge_atTop (c / E Y - b)] with r hr hr'
  intro x hx
  rw [heightCutoff_iff_coordinates hi hK hρ α Y hY]
  refine ⟨fun h => by simpa using h 1 (Γ).one_mem, fun h δ hδ => ?_⟩
  by_contra! hδx
  let t := x⁻¹ * g₀ * x
  obtain ⟨k,hk,he⟩ := hK.exists_height_mul_eq_add (δ * x) t
  have he' : z ((δ * x) * t) = z (δ * x) + z (k * t) := by
    obtain ⟨m,hm⟩ := hρ.surjective ((1 : ℝ) ⊗ₜ[ℤ] α)
    simp only [cutoffCoordinate, height, eval_eq_pair, ← hm, pair_toA0, he, map_add, add_div]
  have ht : b ≤ z (k * t) := hb ⟨k * t, mul_mem_mul hk hx, rfl⟩
  have ht' : c / E Y < z ((δ * g₀ * δ⁻¹) * (δ * x)) := by
    rw [show δ * g₀ * δ⁻¹ * (δ * x) = δ * x * t by dsimp [t]; group, he']
    linarith only [hr', hδx, ht]
  have hbδ := hu δ hδ (hc (δ * x) _ ((Γ).mul_mem ((Γ).mul_mem hδ hg₀) ((Γ).inv_mem hδ))
    (hd _ (hr.trans_lt hδx)) (hd _ ht'))
  rw [cutoffCoordinate, height_parabolicRationalImage_mul hi hK hρ hbδ] at hδx
  exact hδx.not_ge h

end Langlands.KazhdanPatterson.RankTwoMoments
