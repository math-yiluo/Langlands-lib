import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorDuality
import Langlands.Covering.KazhdanPatterson.KPInductionContragredient
import Langlands.Covering.KazhdanPatterson.KPSegmentDualSupport
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso

/-! # The reducibility exponent of the smooth dual -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u uA uG v

private theorem inverse_inverse_character {A : Type uA} [CommGroup A]
    (ε : FaithfulCoefficientCharacter A) : ε.inverse.inverse = ε :=
  Subtype.ext (inv_inv ε.val)

private def castGenuineCharacter {A : Type uA} [CommGroup A] {G : Type uG} [Group G]
    [TopologicalSpace G] {ι : A →* G} {ε ε' : FaithfulCoefficientCharacter A}
    (h : ε = ε') (V : GenuineSmoothRep.{uA, uG, v} ι ε) : GenuineSmoothRep.{uA, uG, v} ι ε' :=
  ⟨V.obj, h ▸ V.property⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The locally split cover has cofinal compact open subgroups. -/
theorem kpCover_compactOpenCofinal {A : Type uA} [CommGroup A] {r : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) A) (D : LocalSplitData (projection σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    CompactOpenCofinal σ.Extension := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact Aubert.General.compactOpenCofinal_of_nonarchimedean _

section Transport

variable {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ))
  {ε ε' : FaithfulCoefficientCharacter A}
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

private theorem tensor_cast_character (h : ε = ε')
    (π : ∀ i : Fin B.length, letI := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max u uA, v} (inl (twistedBlockCocycle B κ H c i)) ε)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : letI := D.topology
      GenuineSmoothRep.{uA, max u uA, v} (leviPreimageCoefficientInclusion B σ) ε)
    (hτ : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ) :
    IsGenuineMetaplecticTensorProduct B e σ he D ε' κ H c m hexp Dᵢ hB
      (fun i => letI := (Dᵢ i).topology; castGenuineCharacter h (π i)) ω
      (letI := D.topology; castGenuineCharacter h τ) := by
  subst ε'
  exact hτ

end Transport

variable {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) {r : ℕ} (hr : 0 < r)

local notation "σ" => (fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

private def reducibilityFamily (ε' : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (ρ : letI := (D r).topology; GenuineSmoothRep.{u, u, v} (inl (σ r)) ε') (s : ℝ) :
    ∀ i : Fin (Shahidi.twoBlocks r r hr hr).length,
      let b := (Shahidi.twoBlocks r r hr hr).size i
      letI := (D b).topology
      GenuineSmoothRep.{u, u, v} (inl (σ b)) ε' :=
  twoBlocksFamily (T := fun b => letI := (D b).topology;
    GenuineSmoothRep.{u, u, v} (inl (σ b)) ε') hr hr ρ
    (letI := (D r).topology
     (kpRealPowerTwist (inl (σ r)) (projection (σ r)) (D r).continuous_projection
       (projection_inl (σ r)) ε' s).obj ρ)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Smooth duality preserves the positive reducibility exponent. The test at `s` for the
contragredient corresponds to the test at `-s` for the original representation. -/
theorem IsKPReducibilityExponent.contragredient
    (ρ : letI := (D r).topology; GenuineSmoothRep.{u, u, v} (inl (σ r)) ε) {s₀ : ℝ}
    (h : IsKPReducibilityExponent hn hA K H c D ε hr ρ s₀)
    (ha : letI := (D r).topology; ρ.obj.IsAdmissible)
    (hi : letI := (D r).topology; ρ.obj.IsIrreducible) :
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    IsKPReducibilityExponent hn hA K H c D ε.inverse hr ρ.contragredient s₀ := by
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (σ r).Extension := (D r).isTopologicalGroup
  let _ : TopologicalSpace (σ (r + r)).Extension := (D (r + r)).topology
  let _ : IsTopologicalGroup (σ (r + r)).Extension := (D (r + r)).isTopologicalGroup
  let B := Shahidi.twoBlocks r r hr hr
  let κ (i : Fin B.length) := K (B.size i)
  let Dᵢ (i : Fin B.length) := D (B.size i)
  let p := projection (σ r)
  let hp := (D r).continuous_projection
  let hG := kpCover_compactOpenCofinal (σ r) (D r)
  let hG₂ := kpCover_compactOpenCofinal (σ (r + r)) (D (r + r))
  let ρv := ρ.contragredient
  have hav : ρv.obj.IsAdmissible := (SmoothRep.isAdmissible_contragredient_iff hG ρ.obj).mpr ha
  have hiv : ρv.obj.IsIrreducible := (SmoothRep.isIrreducible_contragredient_iff hG ρ.obj ha).mpr hi
  have hε := inverse_inverse_character ε
  refine ⟨h.1, ?_⟩
  intro m s ω τ hτ
  let π := reducibilityFamily K H c D hr ε.inverse ρv s
  let π' := reducibilityFamily K H c D hr ε ρ (-s)
  change IsGenuineMetaplecticTensorProduct B n (σ (r + r)) hn (D (r + r)) ε.inverse
    κ H c m hA Dᵢ Nat.zero_lt_two π ω τ at hτ
  have hπa (i : Fin B.length) : letI := (Dᵢ i).topology; (π i).obj.IsAdmissible := by
    fin_cases i
    · exact hav
    · exact (SmoothRep.isAdmissible_twist_iff (kpRealPowerCharacter p s)
        (isOpen_ker_kpRealPowerCharacter p hp s) ρv.obj).mpr hav
  have hπi (i : Fin B.length) : letI := (Dᵢ i).topology; (π i).obj.IsIrreducible := by
    fin_cases i
    · exact hiv
    · exact (SmoothRep.isIrreducible_twist_iff (kpRealPowerCharacter p s)
        (isOpen_ker_kpRealPowerCharacter p hp s) ρv.obj).mpr hiv
  let πv := kpBlockContragredient B ε.inverse κ H c Dᵢ π
  have hτv : IsGenuineMetaplecticTensorProduct B n (σ (r + r)) hn (D (r + r)) ε.inverse.inverse
      κ H c m hA Dᵢ Nat.zero_lt_two πv ω⁻¹ τ.contragredient :=
    IsGenuineMetaplecticTensorProduct.contragredient B n (σ (r + r)) hn (D (r + r)) ε.inverse
      κ H c m hA Dᵢ Nat.zero_lt_two π hπa hπi hτ
  let τ' := castGenuineCharacter hε τ.contragredient
  have hτ' := tensor_cast_character B n (σ (r + r)) hn (D (r + r))
    κ H c m hA Dᵢ Nat.zero_lt_two hε πv ω⁻¹ τ.contragredient hτv
  have hτ'' : IsGenuineMetaplecticTensorProduct B n (σ (r + r)) hn (D (r + r)) ε
      κ H c m hA Dᵢ Nat.zero_lt_two π' ω⁻¹ τ' := by
    refine IsGenuineMetaplecticTensorProduct.of_block_isos B n (σ (r + r)) hn (D (r + r)) ε
      κ H c m hA Dᵢ Nat.zero_lt_two ?_ hτ'
    intro i
    refine Fin.cases (n := 1) ?_ (fun j => ?_) i
    · exact ObjectProperty.isoMk _ (SmoothRep.bidualIso hG ρ.obj ha).symm
    · have hzero : j = 0 := Subsingleton.elim _ _
      subst j
      apply ObjectProperty.isoMk
      let e := kpRealPowerTwistContragredient (inl (σ r)) p hp (projection_inl (σ r)) ε.inverse s ρv
      exact (ObjectProperty.ι _).mapIso e ≪≫ SmoothRep.twistIso (kpRealPowerCharacter p (-s))
        (isOpen_ker_kpRealPowerCharacter p hp (-s)) (SmoothRep.bidualIso hG ρ.obj ha).symm
  let I := ((kpNormalizedInduction (σ (r + r)) (D (r + r)) hn ε.inverse B).obj τ).obj
  let I' := ((kpNormalizedInduction (σ (r + r)) (D (r + r)) hn ε B).obj τ').obj
  have hτa := IsGenuineMetaplecticTensorProduct.isAdmissible B n (σ (r + r)) hn (D (r + r))
    ε.inverse κ H c m hA Dᵢ Nat.zero_lt_two π hπa hτ
  have hIa : I.IsAdmissible := kpNormalizedInduction_isAdmissible (σ (r + r)) (D (r + r)) hn
    ε.inverse B τ hτa
  let e : I.contragredient ≅ I' := (ObjectProperty.ι _).mapIso
    (kpNormalizedInductionContragredientIso (σ (r + r)) (D (r + r)) hn ε.inverse B τ hτa)
  have he : I.IsIrreducible ↔ I'.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hG₂ I hIa).symm.trans
      ⟨SmoothRep.isIrreducible_of_iso e, SmoothRep.isIrreducible_of_iso e.symm⟩
  change (¬ I.IsIrreducible) ↔ _
  rw [not_congr he, h.2 m (-s) ω⁻¹ τ' hτ'']
  constructor <;> rintro (hs | hs)
  · right
    linarith
  · left
    linarith
  · right
    linarith
  · left
    linarith

end Langlands.KazhdanPatterson
