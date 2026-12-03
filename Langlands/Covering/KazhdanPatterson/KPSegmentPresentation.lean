import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.JacquetLanglands.UnitarizableEssentiallySquareIntegrable
import Mathlib.Order.Hom.Set

/-! # Independence of the presentation of a genuine cuspidal segment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (determinant)
open NormalizedTwoCocycle.Extension (inl projection projection_inl projection_sectionMap sectionMap)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

private theorem exists_center_with_detNorm_between_zero_one {r : ℕ} (hr : 0 < r)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) :
    ∃ z : Subgroup.center σ.Extension,
      let b := LocalField.residueNormalizedAbsoluteValue F (determinant (projection σ z.val) : F)
      0 < b ∧ b < 1 := by
  let a := JacquetLanglands.uniformizerScalarCenter F r
  let g := sectionMap σ (a : GeneralLinear r F)
  have hz : g ^ n ∈ Subgroup.center σ.Extension := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hk : ⁅g, x⁆ ∈ (projection σ).ker := by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      change Commute (projection σ (sectionMap σ (a : GeneralLinear r F))) (projection σ x)
      rw [projection_sectionMap]
      exact (Subgroup.mem_center_iff.mp a.property _).symm
    exact (pow_mul_eq_mul_pow_of_commutator_mem_center n (σ.ker_projection_le_center hk)
      (σ.ker_projection_pow n (fun b => Subtype.ext b.property) _ hk)).symm
  refine ⟨⟨g ^ n, hz⟩, ?_⟩
  change 0 < LocalField.residueNormalizedAbsoluteValue F (determinant (projection σ (g ^ n)) : F) ∧
    LocalField.residueNormalizedAbsoluteValue F (determinant (projection σ (g ^ n)) : F) < 1
  have hdet : (determinant (a : GeneralLinear r F) : F) = LocalField.uniformizer F ^ r := by
    change Matrix.det (Matrix.scalar (Fin r) (LocalField.uniformizer F)) = _
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  dsimp only [g]
  rw [map_pow, projection_sectionMap, map_pow, Units.val_pow_eq_pow_val, map_pow, hdet, map_pow,
    LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one]
  have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have hqi : 0 < (LocalField.residueCardinality F : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hq)
  have hp := pow_lt_one₀ hqi.le (inv_lt_one_of_one_lt₀ hq) hr.ne'
  exact ⟨pow_pos (pow_pos hqi r) n, pow_lt_one₀ (pow_pos hqi r).le hp (NeZero.ne n)⟩

set_option maxHeartbeats 1500000 in
private theorem ordered_twistClasses_eq {r k : ℕ} (hr : 0 < r)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    letI := D.topology
    let Tw := fun s => kpRealPowerTwist (inl σ) (projection σ) D.continuous_projection
      (projection_inl σ) ε s
    ∀ (ρ π : GenuineSmoothRep.{u, u, u} (inl σ) ε),
      ρ.obj.IsIrreducible → π.obj.IsIrreducible →
      ∀ (f g : Fin k → ℝ), StrictMono f → StrictMono g →
        Set.range (fun i => ((Tw (f i)).obj ρ).obj.isoClass) =
          Set.range (fun j => ((Tw (g j)).obj π).obj.isoClass) →
        ∀ i, ((Tw (f i)).obj ρ).obj.isoClass = ((Tw (g i)).obj π).obj.isoClass := by
  let := D.topology
  intro Tw ρ π hρ hπ f g hf hg hset
  obtain ⟨z, hb0, hb1⟩ := exists_center_with_detNorm_between_zero_one hr σ
  obtain ⟨ωρ, hωρ⟩ := exists_centralCharacter_of_irreducible_localCover σ D ρ.obj hρ
  obtain ⟨ωπ, hωπ⟩ := exists_centralCharacter_of_irreducible_localCover σ D π.obj hπ
  let b := LocalField.residueNormalizedAbsoluteValue F (determinant (projection σ z.val) : F)
  let weight (ω : ℂˣ) (s : ℝ) : ℝ := -(b ^ s * ‖(ω : ℂ)‖)
  have hweight (ω : ℂˣ) : StrictMono (weight ω) := by
    intro x y hxy
    exact neg_lt_neg (mul_lt_mul_of_pos_right
      (Real.strictAnti_rpow_of_base_lt_one hb0 hb1 hxy) (norm_pos_iff.mpr ω.ne_zero))
  let left (i : Fin k) := ((Tw (f i)).obj ρ).obj.isoClass
  let right (j : Fin k) := ((Tw (g j)).obj π).obj.isoClass
  have heq {i j : Fin k} (h : left i = right j) : weight (ωρ z) (f i) = weight (ωπ z) (g j) := by
    obtain ⟨e⟩ := (SmoothRep.isoClass_eq_iff _ _).mp h
    let E := SmoothRep.equivOfIso e
    let L : (ρ.obj : Type u) ≃ₗ[ℂ] (π.obj : Type u) := E.toLinearEquiv
    let := hρ
    let : Nontrivial ρ.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension)
      ρ.obj.representation.asModule
    obtain ⟨v, hv⟩ := exists_ne (0 : ρ.obj)
    have hLv : L v ≠ 0 := by
      intro hzero
      apply hv
      exact L.injective (by simpa only [map_zero] using hzero)
    have hintertwine := Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap z.val v
    change L ((kpRealPowerCharacter (projection σ) (f i) z.val : ℂ) • ρ.obj.representation z.val v) =
      (kpRealPowerCharacter (projection σ) (g j) z.val : ℂ) • π.obj.representation z.val (L v)
      at hintertwine
    simp only [hωρ z, hωπ z, map_smul, smul_smul] at hintertwine
    have hs := smul_left_injective ℂ hLv hintertwine
    have hnorm (s : ℝ) : ‖(kpRealPowerCharacter (projection σ) s z.val : ℂ)‖ = b ^ s := by
      rw [coe_kpRealPowerCharacter, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (Real.rpow_nonneg hb0.le s)
    have h := congrArg (fun z : ℂ => -‖z‖) hs
    simpa only [norm_mul, hnorm, weight] using h
  have hrange₁ : Set.range (fun i => weight (ωρ z) (f i)) ⊆
      Set.range (fun j => weight (ωπ z) (g j)) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hset ▸ Set.mem_range_self (f := left) i
    exact ⟨j, (heq hj.symm).symm⟩
  have hrange₂ : Set.range (fun j => weight (ωπ z) (g j)) ⊆
      Set.range (fun i => weight (ωρ z) (f i)) := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hset.symm ▸ Set.mem_range_self (f := right) j
    exact ⟨i, heq hi⟩
  have hf' : StrictMono fun i => weight (ωρ z) (f i) := (hweight _).comp hf
  have hg' : StrictMono fun j => weight (ωπ z) (g j) := (hweight _).comp hg
  have hpos := hf'.eq_of_range_eq hg' (Set.Subset.antisymm hrange₁ hrange₂)
  intro i
  obtain ⟨j, hj⟩ := hset ▸ Set.mem_range_self (f := left) i
  have hij := hg'.injective ((heq hj.symm).symm.trans (congrFun hpos i))
  rw [hij] at hj
  exact hj.symm

section Presentations

variable {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

set_option maxHeartbeats 1500000 in
/-- Presentations of the same cuspidal segment agree at each position. -/
def KPCuspidalSegment.memberIsoOfSupportEq
    (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (hr : Δ.val.rank = Γ.val.rank) (hl : Δ.val.length = Γ.val.length)
    (hs : Δ.val.support = Γ.val.support) (i : Fin Δ.val.length) :
    let Rep := fun r =>
      KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε
    letI := (D Γ.val.rank).topology
    Eq.ndrec (motive := Rep) (Δ.val.member i) hr ≅ Γ.val.member i := by
  obtain ⟨⟨r, hr₀, ρ, s, a, k, hk⟩, hΔ⟩ := Δ
  obtain ⟨⟨r', hr₀', π, t, b, k', hk'⟩, hΓ⟩ := Γ
  change r = r' at hr
  change k = k' at hl
  subst r'
  subst k'
  let := (D r).topology
  let G := fun r => (K r).pointwiseMul (determinantTwist H c)
  let σ := G r
  let Tw := fun s => kpRealPowerTwist (inl σ) (projection σ) (D r).continuous_projection
    (projection_inl σ) ε s
  let f (i : Fin k) := s * ((a : ℝ) + (i.val : ℝ))
  let g (i : Fin k) := t * ((b : ℝ) + (i.val : ℝ))
  have hstep₁ : 0 < s := hΔ.2.1
  have hstep₂ : 0 < t := hΓ.2.1
  have mono {s : ℝ} (hs : 0 < s) (a : ℤ) :
      StrictMono (fun i : Fin k => s * ((a : ℝ) + (i.val : ℝ))) := by
    intro i j hij
    have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
    exact mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl hij') hs
  let left (i : Fin k) := ((Tw (f i)).obj ρ).obj.isoClass
  let right (i : Fin k) := ((Tw (g i)).obj π).obj.isoClass
  let C := Σ r : ℕ, letI := (D r).topology; SmoothRep.IsoClass.{0, u, u} ℂ (G r).Extension
  let taggedLeft (i : Fin k) : C := ⟨r, left i⟩
  let taggedRight (i : Fin k) : C := ⟨r, right i⟩
  change Set.range taggedLeft = Set.range taggedRight at hs
  have hset : Set.range left = Set.range right := by
    apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      have hmem : taggedLeft j ∈ Set.range taggedRight := hs ▸ Set.mem_range_self j
      obtain ⟨l, h⟩ := hmem
      change (⟨r, right l⟩ : C) = (⟨r, left j⟩ : C) at h
      exact ⟨l, eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    · rintro _ ⟨j, rfl⟩
      have hmem : taggedRight j ∈ Set.range taggedLeft := hs.symm ▸ Set.mem_range_self j
      obtain ⟨l, h⟩ := hmem
      change (⟨r, left l⟩ : C) = (⟨r, right j⟩ : C) at h
      exact ⟨l, eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have h := ordered_twistClasses_eq hr₀ σ (D r) ε ρ π hΔ.1.1 hΓ.1.1 f g
    (mono hstep₁ a) (mono hstep₂ b) hset i
  exact (genuineSmoothProperty (inl σ) ε).fullyFaithfulι.preimageIso
    ((SmoothRep.isoClass_eq_iff _ _).mp h).some

set_option maxHeartbeats 100000 in
/-- The two segment constituent predicates depend on the support and the degree-transported
ambient central character. -/
theorem KPCuspidalSegment.constituents_of_support_eq
    (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (hr : Δ.val.rank = Γ.val.rank) (hl : Δ.val.length = Γ.val.length)
    (hs : Δ.val.support = Γ.val.support) :
    let G := fun r => (K r).pointwiseMul (determinantTwist H c)
    let Rep := fun r => KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε
    let hd : Δ.val.degree = Γ.val.degree := congrArg₂ Nat.mul hl hr
    ∀ (ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ) (X : Rep Δ.val.degree),
      let ω' := Eq.ndrec (motive := fun r => Subgroup.center (G r).Extension →* ℂˣ) ω hd
      let X' := Eq.ndrec (motive := Rep) X hd
      (IsKPSegmentSocle hn hA K H c D ε Δ.val ω X →
        IsKPSegmentSocle hn hA K H c D ε Γ.val ω' X') ∧
      (IsKPSegmentHead hn hA K H c D ε Δ.val ω X →
        IsKPSegmentHead hn hA K H c D ε Γ.val ω' X') := by
  obtain ⟨⟨r, hr₀, ρ, s, a, k, hk⟩, hΔ⟩ := Δ
  obtain ⟨⟨r', hr₀', π, t, b, k', hk'⟩, hΓ⟩ := Γ
  change r = r' at hr
  change k = k' at hl
  subst r'
  subst k'
  intro G Rep hd ω X ω' X'
  dsimp only [ω', X']
  let Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε := ⟨⟨r, hr₀, ρ, s, a, k, hk⟩, hΔ⟩
  let Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε := ⟨⟨r, hr₀', π, t, b, k, hk'⟩, hΓ⟩
  have hiso (i : Fin Δ.val.shape.length) :
      letI := (D (Δ.val.shape.size i)).topology
      Δ.val.factors i ≅ Γ.val.factors i :=
    memberIsoOfSupportEq Δ Γ rfl rfl hs i
  constructor <;> intro h <;> obtain ⟨m, τ, hτ, hX⟩ := h
  all_goals
    refine ⟨m, τ, ?_, hX⟩
    exact IsGenuineMetaplecticTensorProduct.of_block_isos Δ.val.shape n (G Δ.val.degree)
      hn (D Δ.val.degree) ε (fun i => K (Δ.val.shape.size i)) H c m hA
      (fun i => D (Δ.val.shape.size i)) Δ.val.length_pos hiso hτ

end Presentations

end Langlands.KazhdanPatterson
