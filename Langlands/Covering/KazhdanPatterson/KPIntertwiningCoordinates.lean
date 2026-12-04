import Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionStatement
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesGeometry
import Langlands.Covering.KazhdanPatterson.KPUnipotentLiftConjugation
import Langlands.Group.GL.InversionUnipotentHaar

/-! # Inversion coordinates on the lifted intertwining subgroups -/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape upperUnipotent lowerUnipotent permutation weylLong
  inversionUnipotent InversionRoot inversionCoordinates permutationInversionCount)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

section Opposite

variable (R : Type*) [CommRing R] (r : ℕ)

/-- The opposite radical of the singleton shape is the lower unipotent group. -/
theorem singletons_oppositeUnipotentSubgroup_eq_lowerUnipotent :
    (BlockShape.singletons r).oppositeUnipotentSubgroup R = lowerUnipotent r R := by
  ext g
  rw [BlockShape.mem_oppositeUnipotentSubgroup_iff, BlockShape.mem_oppositeParabolic_iff,
    GeneralLinear.mem_lowerUnipotent_iff]
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have hg := h i j 0 0 hij
      rwa [BlockShape.singletons_index, BlockShape.singletons_index] at hg
    · have hg := hd i 0 0
      rwa [BlockShape.singletons_index, ite_eq_left rfl] at hg
  · rintro ⟨h, hd⟩
    refine ⟨fun i j a b hij => ?_, fun i a b => ?_⟩
    · rw [BlockShape.singletons_index, BlockShape.singletons_index]
      exact h i j hij
    · obtain rfl : a = b := Subsingleton.elim a b
      rw [BlockShape.singletons_index, ite_eq_left rfl]
      exact hd i

end Opposite

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The canonical section of the projection over the lower unipotent group, the opposite
singleton radical. -/
abbrev kpLowerSection :
    (BlockShape.singletons (m + 1)).oppositeUnipotentSubgroup F →* σ.Extension :=
  (oppositeBlockUnipotentSplitting (BlockShape.singletons (m + 1)) n hn (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val

theorem mem_kpOppositeRadical_iff (x : σ.Extension) :
    x ∈ @ClosedSemidirect.Triple.U σ.Extension _ D.topology
        (kpOppositeParabolicTriple σ D hn (BlockShape.singletons (m + 1))) ↔
      x ∈ (kpLowerSection σ hn).range :=
  Iff.rfl

/-- Conjugation of a canonical upper unipotent lift into the opposite radical: if
`q(g)⁻¹ u q(g)` is lower unipotent, then `g⁻¹ s(u) g` is the canonical lift of it. The proof
compares the opposite section with its conjugate by a lift of the long Weyl element, and
applies the conjugation rule for the upper unipotent section to that lift times `g⁻¹`. -/
theorem inv_mul_kpUpperUnipotentLift_mul_mem (g : σ.Extension) (u : upperUnipotent (m + 1) F)
    (hu : (projection σ g)⁻¹ * u.val * projection σ g ∈ lowerUnipotent (m + 1) F) :
    g⁻¹ * kpUpperUnipotentLift σ hn u * g ∈ (kpLowerSection σ hn).range := by
  let B := BlockShape.singletons (m + 1)
  let q := projection σ
  let S := (glUpperUnipotentSplitting n hn q (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default
  let L := weylLong (m + 1) F
  obtain ⟨ℓ, hℓ⟩ := projection_surjective σ L
  have hB : B.oppositeUnipotentSubgroup F = lowerUnipotent (m + 1) F :=
    singletons_oppositeUnipotentSubgroup_eq_lowerUnipotent F (m + 1)
  have hlow : ∀ v : B.oppositeUnipotentSubgroup F, v.val ∈ lowerUnipotent (m + 1) F := by
    intro v
    rw [← hB]
    exact v.property
  let φ : B.oppositeUnipotentSubgroup F →* upperUnipotent (m + 1) F :=
    ((MulAut.conj L).toMonoidHom.comp (B.oppositeUnipotentSubgroup F).subtype).codRestrict _
      (fun v => hlow v)
  let s' : {s : B.oppositeUnipotentSubgroup F →* σ.Extension // ∀ v, q (s v) = v.val} :=
    ⟨(MulAut.conj ℓ⁻¹).toMonoidHom.comp (S.val.comp φ), fun v => by
      change q (ℓ⁻¹ * S.val (φ v) * ℓ⁻¹⁻¹) = v.val
      rw [inv_inv, map_mul, map_mul, map_inv, S.property, hℓ]
      change L⁻¹ * (L * v.val * L⁻¹) * L = v.val
      group⟩
  have hs' := (oppositeBlockUnipotentSplitting B n hn (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).uniq s'
  let x := ℓ * g⁻¹
  have hxq : q x = L * (q g)⁻¹ := by
    change q (ℓ * g⁻¹) = L * (q g)⁻¹
    rw [map_mul, map_inv, hℓ]
  have hx : q x * u.val * (q x)⁻¹ ∈ upperUnipotent (m + 1) F := by
    have he : q x * u.val * (q x)⁻¹ = L * ((q g)⁻¹ * u.val * q g) * L⁻¹ := by
      rw [hxq]
      group
    rw [he]
    exact hu
  have hconj := conj_glUpperUnipotentSplitting hn (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) x u hx
  have hv : (q g)⁻¹ * u.val * q g ∈ B.oppositeUnipotentSubgroup F := by
    rw [hB]
    exact hu
  let v : B.oppositeUnipotentSubgroup F := ⟨(q g)⁻¹ * u.val * q g, hv⟩
  refine ⟨v, ?_⟩
  have h1 := congrArg
    (fun s : {s : B.oppositeUnipotentSubgroup F →* σ.Extension // ∀ v, q (s v) = v.val} =>
      s.val v) hs'
  change s'.val v = kpLowerSection σ hn v at h1
  rw [← h1]
  have hφ : φ v = ⟨q x * u.val * (q x)⁻¹, hx⟩ := by
    apply Subtype.ext
    change L * ((q g)⁻¹ * u.val * q g) * L⁻¹ = q x * u.val * (q x)⁻¹
    rw [hxq]
    group
  change ℓ⁻¹ * S.val (φ v) * ℓ⁻¹⁻¹ = g⁻¹ * S.val u * g
  rw [hφ, ← hconj]
  change ℓ⁻¹ * (ℓ * g⁻¹ * S.val u * (ℓ * g⁻¹)⁻¹) * ℓ⁻¹⁻¹ = g⁻¹ * S.val u * g
  group

theorem kpWhittakerLift_val (u : upperUnipotent (m + 1) F) :
    (kpWhittakerLift σ D hn u).val = kpUpperUnipotentLift σ hn u :=
  blockUnipotentSplitting_apply hn (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) (BlockShape.singletons (m + 1)) _

theorem kpUpperUnipotentLift_mem (u : upperUnipotent (m + 1) F) :
    kpUpperUnipotentLift σ hn u ∈ kpWhittakerSubgroup σ D hn := by
  rw [← kpWhittakerLift_val σ D hn u]
  exact (kpWhittakerLift σ D hn u).property

/-- An element of the lifted upper unipotent group is the canonical lift of its projection. -/
theorem kpUpperUnipotentLift_projection {a : σ.Extension} (ha : a ∈ kpWhittakerSubgroup σ D hn)
    (hq : projection σ a ∈ upperUnipotent (m + 1) F) :
    kpUpperUnipotentLift σ hn ⟨projection σ a, hq⟩ = a := by
  have h := kpWhittakerLift_projection σ D hn ⟨a, ha⟩
  rw [← kpWhittakerLift_val σ D hn]
  exact congrArg Subtype.val h

/-- The lifted intertwining subgroup consists of the canonical lifts of the upper unipotent
`u` with `q(g)⁻¹ u q(g)` lower unipotent. -/
theorem mem_kpIntertwiningSubgroup_iff {g a : σ.Extension} :
    a ∈ kpIntertwiningSubgroup σ D hn g ↔ ∃ u : upperUnipotent (m + 1) F,
      (projection σ g)⁻¹ * u.val * projection σ g ∈ lowerUnipotent (m + 1) F ∧
        kpUpperUnipotentLift σ hn u = a := by
  constructor
  · rintro ⟨ha₁, ha₂⟩
    have hq := kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ ha₁
    refine ⟨⟨projection σ a, hq⟩, ?_, kpUpperUnipotentLift_projection σ D hn ha₁ hq⟩
    obtain ⟨v, hv⟩ : g⁻¹ * a * g⁻¹⁻¹ ∈ (kpLowerSection σ hn).range := ha₂
    have hvq := congrArg (projection σ) hv
    rw [inv_inv] at hvq
    have hp := (oppositeBlockUnipotentSplitting (BlockShape.singletons (m + 1)) n hn
      (projection_surjective σ) σ.ker_projection_le_center
      (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.property v
    change projection σ (kpLowerSection σ hn v) = v.val at hp
    rw [hp, map_mul, map_mul, map_inv] at hvq
    change (projection σ g)⁻¹ * projection σ a * projection σ g ∈ lowerUnipotent (m + 1) F
    rw [← hvq, ← singletons_oppositeUnipotentSubgroup_eq_lowerUnipotent F (m + 1)]
    exact v.property
  · rintro ⟨u, hu, rfl⟩
    refine ⟨kpUpperUnipotentLift_mem σ D hn u, ?_⟩
    change g⁻¹ * kpUpperUnipotentLift σ hn u * g⁻¹⁻¹ ∈ (kpLowerSection σ hn).range
    rw [inv_inv]
    exact inv_mul_kpUpperUnipotentLift_mul_mem σ hn g u hu

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For a permutation matrix, the lower unipotent conjugation condition cuts out
`U ∩ w U⁻ w⁻¹`. -/
theorem permutation_conj_mem_lowerUnipotent_iff {w : Equiv.Perm (Fin (m + 1))}
    {u : GeneralLinear (m + 1) F} (hu : u ∈ upperUnipotent (m + 1) F) :
    (permutation (m + 1) F w)⁻¹ * u * permutation (m + 1) F w ∈ lowerUnipotent (m + 1) F ↔
      u ∈ inversionUnipotent F w := by
  have hinv : permutation (m + 1) F w⁻¹ = (permutation (m + 1) F w)⁻¹ := map_inv _ w
  rw [show u ∈ inversionUnipotent F w ↔ u ∈ upperUnipotent (m + 1) F ∧
      permutation (m + 1) F w⁻¹ * u * (permutation (m + 1) F w⁻¹)⁻¹ ∈ lowerUnipotent (m + 1) F
    from Iff.rfl, hinv, inv_inv]
  exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩

variable {σ D hn}
variable {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}

theorem projection_mem_inversionUnipotent (hg : projection σ g = permutation (m + 1) F w) (a : kpIntertwiningSubgroup σ D hn g) :
    projection σ a.val ∈ inversionUnipotent F w := by
  obtain ⟨u, hu, hua⟩ := (mem_kpIntertwiningSubgroup_iff σ D hn).mp a.property
  rw [← hua, projection_kpUpperUnipotentLift]
  rw [hg] at hu
  exact (permutation_conj_mem_lowerUnipotent_iff u.property).mp hu

variable (σ hn) in
/-- The canonical lift of the point of `U ∩ w U⁻ w⁻¹` with inversion coordinates `X`. -/
def kpInversionLift (w : Equiv.Perm (Fin (m + 1))) (X : InversionRoot w → F) : σ.Extension :=
  kpUpperUnipotentLift σ hn ⟨((inversionCoordinates w).symm X).val,
    GeneralLinear.inversionUnipotent_le_upperUnipotent w ((inversionCoordinates w).symm X).2⟩

theorem projection_kpInversionLift (X : InversionRoot w → F) :
    projection σ (kpInversionLift σ hn w X) = ((inversionCoordinates w).symm X).val :=
  projection_kpUpperUnipotentLift σ hn _

theorem kpInversionLift_mem (hg : projection σ g = permutation (m + 1) F w) (X : InversionRoot w → F) :
    kpInversionLift σ hn w X ∈ kpIntertwiningSubgroup σ D hn g := by
  refine (mem_kpIntertwiningSubgroup_iff σ D hn).mpr ⟨_, ?_, rfl⟩
  rw [hg]
  exact (permutation_conj_mem_lowerUnipotent_iff
    (GeneralLinear.inversionUnipotent_le_upperUnipotent w ((inversionCoordinates w).symm X).2)).mpr
      ((inversionCoordinates w).symm X).2

variable (D hn) in
theorem continuous_kpInversionLift (w : Equiv.Perm (Fin (m + 1))) :
    letI := D.topology
    Continuous (kpInversionLift σ hn w) := by
  let : TopologicalSpace σ.Extension := D.topology
  have he : kpInversionLift σ hn w = fun X => (kpWhittakerLift σ D hn
      ⟨((inversionCoordinates w).symm X).val, GeneralLinear.inversionUnipotent_le_upperUnipotent w
        ((inversionCoordinates w).symm X).2⟩).val := by
    funext X
    exact (kpWhittakerLift_val σ D hn _).symm
  rw [he]
  exact continuous_subtype_val.comp ((continuous_kpWhittakerLift σ D hn).comp
    ((continuous_subtype_val.comp (inversionCoordinates w).symm.continuous).subtype_mk _))

variable (D hn) in
/-- Inversion coordinates on the lifted intertwining subgroup of a lift of a permutation
matrix: the entries of the projection at the inversion roots. -/
def kpInversionCoordinates (hg : projection σ g = permutation (m + 1) F w) :
    letI := D.topology
    kpIntertwiningSubgroup σ D hn g ≃ₜ (InversionRoot w → F) :=
  letI := D.topology
  { toFun := fun a => inversionCoordinates w ⟨projection σ a.val,
      projection_mem_inversionUnipotent hg a⟩
    invFun := fun X => ⟨kpInversionLift σ hn w X, kpInversionLift_mem hg X⟩
    left_inv := fun a => by
      apply Subtype.ext
      change kpUpperUnipotentLift σ hn ⟨((inversionCoordinates w).symm
        (inversionCoordinates w ⟨projection σ a.val, _⟩)).val, _⟩ = a.val
      simp only [Homeomorph.symm_apply_apply]
      exact kpUpperUnipotentLift_projection σ D hn a.property.1 _
    right_inv := fun X => by
      change inversionCoordinates w ⟨projection σ (kpInversionLift σ hn w X), _⟩ = X
      convert Homeomorph.apply_symm_apply (inversionCoordinates w) X using 1
      exact congrArg _ (Subtype.ext (projection_kpInversionLift X))
    continuous_toFun := (inversionCoordinates w).continuous.comp
      ((D.continuous_projection.comp continuous_subtype_val).subtype_mk _)
    continuous_invFun := (continuous_kpInversionLift D hn w).subtype_mk _ }

@[simp]
theorem kpInversionCoordinates_symm_val (hg : projection σ g = permutation (m + 1) F w) (X : InversionRoot w → F) :
    letI := D.topology
    ((kpInversionCoordinates D hn hg).symm X).val = kpInversionLift σ hn w X :=
  rfl

/-! ### Length-additive products -/

/-- For a length-additive product `w₁ w₂` and a lift `g₁` of `w₁`, the product
`g₁ a₂ g₁⁻¹ a₁` of canonical lifts is the canonical lift of the linear product. -/
theorem kpInversionLift_mul {w₁ w₂ : Equiv.Perm (Fin (m + 1))}
    (h : permutationInversionCount (m + 1) (w₁ * w₂) =
      permutationInversionCount (m + 1) w₁ + permutationInversionCount (m + 1) w₂)
    {g₁ : σ.Extension} (h₁ : projection σ g₁ = permutation (m + 1) F w₁)
    (X₂ : InversionRoot w₂ → F) (X₁ : InversionRoot w₁ → F) :
    g₁ * kpInversionLift σ hn w₂ X₂ * g₁⁻¹ * kpInversionLift σ hn w₁ X₁ =
      kpInversionLift σ hn (w₁ * w₂) (inversionCoordinates (w₁ * w₂)
        (GeneralLinear.inversionProduct h ((inversionCoordinates w₂).symm X₂)
          ((inversionCoordinates w₁).symm X₁))) := by
  let a₂ := (inversionCoordinates (F := F) w₂).symm X₂
  let a₁ := (inversionCoordinates (F := F) w₁).symm X₁
  have hc : permutation (m + 1) F w₁ * a₂.val * (permutation (m + 1) F w₁)⁻¹ ∈
      inversionUnipotent F (w₁ * w₂) :=
    GeneralLinear.permutation_conj_mem_inversionUnipotent_mul h a₂.2
  have hx : projection σ g₁ * a₂.val * (projection σ g₁)⁻¹ ∈ upperUnipotent (m + 1) F := by
    rw [h₁]
    exact GeneralLinear.inversionUnipotent_le_upperUnipotent _ hc
  have hconj := conj_glUpperUnipotentSplitting hn (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) g₁
    ⟨a₂.val, GeneralLinear.inversionUnipotent_le_upperUnipotent w₂ a₂.2⟩ hx
  change g₁ * kpUpperUnipotentLift σ hn _ * g₁⁻¹ = kpUpperUnipotentLift σ hn _ at hconj
  rw [kpInversionLift, kpInversionLift, hconj, ← map_mul, kpInversionLift]
  congr 1
  apply Subtype.ext
  simp only [Homeomorph.symm_apply_apply]
  change projection σ g₁ * a₂.val * (projection σ g₁)⁻¹ * a₁.val =
    permutation (m + 1) F w₁ * a₂.val * (permutation (m + 1) F w₁)⁻¹ * a₁.val
  rw [h₁]

/-! ### The coordinate measure -/

variable (D hn) in
/-- The image of the product of an additive measure under the inverse coordinates. -/
def kpInversionMeasure (hg : projection σ g = permutation (m + 1) F w) (μF : @Measure F (borel F)) :
    @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g) :=
  letI : MeasurableSpace F := borel F
  letI := D.topology
  letI := kpIntertwiningBorel σ D hn g
  (Measure.pi fun _ : InversionRoot w => μF).map (kpInversionCoordinates D hn hg).symm

/-- The coordinate measure is left invariant: left translation is triangular in the
coordinates. -/
theorem kpInversionMeasure_isMulLeftInvariant (hg : projection σ g = permutation (m + 1) F w) :
    letI : MeasurableSpace F := borel F
    ∀ (μF : Measure F) [μF.IsAddHaarMeasure],
      letI := D.topology
      letI := kpIntertwiningBorel σ D hn g
      (kpInversionMeasure D hn hg μF).IsMulLeftInvariant := by
  intro μF _
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let U := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace U := kpIntertwiningBorel σ D hn g
  let : BorelSpace U := ⟨rfl⟩
  let Θ := kpInversionCoordinates D hn hg
  refine ⟨fun a => ?_⟩
  let pa : inversionUnipotent F w := ⟨projection σ a.val, projection_mem_inversionUnipotent hg a⟩
  let Lₐ := fun X : InversionRoot w → F => inversionCoordinates w (pa * (inversionCoordinates w).symm X)
  have hL := GeneralLinear.inversionCoordinates_mul_measurePreserving μF pa
  have hΘ : Measurable Θ.symm := Θ.symm.continuous.measurable
  have hmul : Measurable (fun x : U => a * x) := (continuous_const.mul continuous_id).measurable
  have hcomm : (fun x : U => a * x) ∘ Θ.symm = Θ.symm ∘ Lₐ := by
    funext X
    apply Subtype.ext
    change a.val * kpInversionLift σ hn w X = kpInversionLift σ hn w (Lₐ X)
    simp only [Lₐ, kpInversionLift, Homeomorph.symm_apply_apply]
    rw [← kpUpperUnipotentLift_projection σ D hn a.property.1
      (GeneralLinear.inversionUnipotent_le_upperUnipotent w pa.2), ← map_mul]
    rfl
  change Measure.map (fun x : U => a * x) ((Measure.pi fun _ : InversionRoot w => μF).map Θ.symm) =
    (Measure.pi fun _ : InversionRoot w => μF).map Θ.symm
  rw [Measure.map_map hmul hΘ, hcomm, ← Measure.map_map hΘ hL.measurable, hL.map_eq]

/-- The coordinate image of the integral points is the product of the integers. -/
theorem kpInversionCoordinates_symm_preimage_integral (hg : projection σ g = permutation (m + 1) F w) :
    letI := D.topology
    (kpInversionCoordinates D hn hg).symm ⁻¹'
        (kpIntegralIntertwiningSubgroup σ D hn g : Set (kpIntertwiningSubgroup σ D hn g)) =
      Set.univ.pi fun _ : InversionRoot w => (FML.ringOfIntegers F : Set F) := by
  ext X
  simp only [Set.mem_preimage, Set.mem_univ_pi]
  change projection σ (kpInversionLift σ hn w X) ∈
      GeneralLinearGroup.integralSubgroup (Fin (m + 1)) (FML.ringOfIntegers F) ↔ _
  rw [projection_kpInversionLift]
  exact GeneralLinear.inversionCoordinates_symm_mem_integralSubgroup_iff _ w X

/-- The coordinate measure gives the integral points the mass `μF(𝒪) ^ ℓ(w)`. -/
theorem kpInversionMeasure_integral (hg : projection σ g = permutation (m + 1) F w) :
    letI : MeasurableSpace F := borel F
    ∀ (μF : Measure F) [μF.IsAddHaarMeasure],
      kpInversionMeasure D hn hg μF
          (kpIntegralIntertwiningSubgroup σ D hn g : Set (kpIntertwiningSubgroup σ D hn g)) =
        μF (FML.ringOfIntegers F : Set F) ^ permutationInversionCount (m + 1) w := by
  intro μF _
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let U := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace U := kpIntertwiningBorel σ D hn g
  let : BorelSpace U := ⟨rfl⟩
  have hopen : IsOpen (FML.ringOfIntegers F : Set F) :=
    Valuation.isOpen_integer (v := ValuativeRel.valuation F)
  have hK : IsOpen (kpIntegralIntertwiningSubgroup σ D hn g : Set U) :=
    (GeneralLinearGroup.isOpen_integralSubgroup _ _ hopen).preimage
      (D.continuous_projection.comp continuous_subtype_val)
  rw [kpInversionMeasure, Measure.map_apply (kpInversionCoordinates D hn hg).symm.continuous.measurable
    hK.measurableSet, kpInversionCoordinates_symm_preimage_integral, Measure.pi_pi,
    Finset.prod_const, Finset.card_univ, GeneralLinear.card_isInversionRoot]

/-- A Haar measure with the specified mass on the integral points is the coordinate measure. -/
theorem eq_kpInversionMeasure (hg : projection σ g = permutation (m + 1) F w) :
    letI : MeasurableSpace F := borel F
    ∀ (μF : Measure F) [μF.IsAddHaarMeasure]
      (μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)),
      IsKPIntertwiningHaarMeasure σ D hn μF w g μ → μ = kpInversionMeasure D hn hg μF := by
  intro μF _ μ hμ
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let U := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace U := kpIntertwiningBorel σ D hn g
  let : BorelSpace U := ⟨rfl⟩
  let : LocallyCompactSpace U := (isClosed_kpIntertwiningSubgroup σ D hn g).locallyCompactSpace
  let Θ := kpInversionCoordinates D hn hg
  let : SecondCountableTopology U := Θ.secondCountableTopology
  let ρ := kpInversionMeasure D hn hg μF
  let : ρ.IsMulLeftInvariant := kpInversionMeasure_isMulLeftInvariant hg μF
  let : IsFiniteMeasureOnCompacts ρ := Measure.IsFiniteMeasureOnCompacts.map _ Θ.symm
  let : μ.IsHaarMeasure := hμ.1
  have heq := Measure.isMulLeftInvariant_eq_smul ρ μ
  have hρK := kpInversionMeasure_integral (D := D) (hn := hn) hg μF
  have hμK := hμ.2
  have hopen : IsOpen (FML.ringOfIntegers F : Set F) :=
    Valuation.isOpen_integer (v := ValuativeRel.valuation F)
  have hpos : μF (FML.ringOfIntegers F : Set F) ≠ 0 := hopen.measure_ne_zero μF ⟨1, one_mem _⟩
  have hfin : μF (FML.ringOfIntegers F : Set F) ≠ ⊤ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall F 1).measure_ne_top
  have ha0 : μF (FML.ringOfIntegers F : Set F) ^ permutationInversionCount (m + 1) w ≠ 0 :=
    pow_ne_zero _ hpos
  have hat : μF (FML.ringOfIntegers F : Set F) ^ permutationInversionCount (m + 1) w ≠ ⊤ :=
    ENNReal.pow_ne_top hfin
  have hc : (Measure.haarScalarFactor ρ μ : ℝ≥0∞) = 1 := by
    have h := congrArg (fun ν : Measure U => ν (kpIntegralIntertwiningSubgroup σ D hn g : Set U)) heq
    simp only [Measure.smul_apply] at h
    change ρ _ = _ at h
    rw [hρK, hμK] at h
    have h' : (Measure.haarScalarFactor ρ μ : ℝ≥0∞) *
        μF (FML.ringOfIntegers F : Set F) ^ permutationInversionCount (m + 1) w =
          1 * μF (FML.ringOfIntegers F : Set F) ^ permutationInversionCount (m + 1) w := by
      rw [one_mul]
      exact h.symm
    exact (ENNReal.mul_left_inj ha0 hat).mp h'
  have hc' : Measure.haarScalarFactor ρ μ = 1 := by exact_mod_cast hc
  rw [hc', one_smul] at heq
  exact heq.symm

/-- Every Haar measure on the lifted intertwining subgroup is a positive finite multiple of the
coordinate measure. -/
theorem exists_eq_smul_kpInversionMeasure (hg : projection σ g = permutation (m + 1) F w) :
    letI : MeasurableSpace F := borel F
    ∀ (μF : Measure F) [μF.IsAddHaarMeasure]
      (μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)),
      (letI := D.topology; letI := kpIntertwiningBorel σ D hn g; μ.IsHaarMeasure) →
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • kpInversionMeasure D hn hg μF := by
  intro μF _ μ hμ
  let : MeasurableSpace F := borel F
  obtain ⟨μ₀, hμ₀⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn μF inferInstance w g
  have h₀ := eq_kpInversionMeasure hg μF μ₀ hμ₀
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : BorelSpace F := ⟨rfl⟩
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let U := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace U := kpIntertwiningBorel σ D hn g
  let : BorelSpace U := ⟨rfl⟩
  let : LocallyCompactSpace U := (isClosed_kpIntertwiningSubgroup σ D hn g).locallyCompactSpace
  let Θ := kpInversionCoordinates D hn hg
  let : SecondCountableTopology U := Θ.secondCountableTopology
  let : μ.IsHaarMeasure := hμ
  let : μ₀.IsHaarMeasure := hμ₀.1
  refine ⟨Measure.haarScalarFactor μ μ₀, ?_, ENNReal.coe_ne_top, ?_⟩
  · exact ENNReal.coe_ne_zero.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne'
  · rw [← h₀]
    exact Measure.isMulLeftInvariant_eq_smul μ μ₀

/-- Integrals for the coordinate measure are integrals over the inversion coordinates. -/
theorem integral_kpInversionMeasure (hg : projection σ g = permutation (m + 1) F w) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    letI : MeasurableSpace F := borel F
    ∀ (μF : Measure F) (φ : kpIntertwiningSubgroup σ D hn g → E),
      ∫ a, φ a ∂(kpInversionMeasure D hn hg μF) =
        ∫ X, φ ⟨kpInversionLift σ hn w X, kpInversionLift_mem hg X⟩
          ∂(Measure.pi fun _ : InversionRoot w => μF) := by
  intro μF φ
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let U := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace U := kpIntertwiningBorel σ D hn g
  let : BorelSpace U := ⟨rfl⟩
  let e := (kpInversionCoordinates D hn hg).symm.toMeasurableEquiv
  change ∫ a, φ a ∂((Measure.pi fun _ : InversionRoot w => μF).map e) = _
  rw [MeasureTheory.integral_map_equiv]
  rfl

/-- Integrability for the coordinate measure is integrability in the inversion coordinates. -/
theorem integrable_kpInversionMeasure_iff (hg : projection σ g = permutation (m + 1) F w) {E : Type*} [NormedAddCommGroup E] :
    letI : MeasurableSpace F := borel F
    ∀ (μF : Measure F) (φ : kpIntertwiningSubgroup σ D hn g → E),
      Integrable φ (kpInversionMeasure D hn hg μF) ↔
        Integrable (fun X => φ ⟨kpInversionLift σ hn w X, kpInversionLift_mem hg X⟩)
          (Measure.pi fun _ : InversionRoot w => μF) := by
  intro μF φ
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let U := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace U := kpIntertwiningBorel σ D hn g
  let : BorelSpace U := ⟨rfl⟩
  let e := (kpInversionCoordinates D hn hg).symm.toMeasurableEquiv
  change Integrable φ ((Measure.pi fun _ : InversionRoot w => μF).map e) ↔ _
  rw [MeasureTheory.integrable_map_equiv]
  rfl

/-- Lower integrals for the coordinate measure are lower integrals over the inversion
coordinates. -/
theorem lintegral_kpInversionMeasure (hg : projection σ g = permutation (m + 1) F w) :
    letI : MeasurableSpace F := borel F
    ∀ (μF : Measure F) (φ : kpIntertwiningSubgroup σ D hn g → ℝ≥0∞),
      ∫⁻ a, φ a ∂(kpInversionMeasure D hn hg μF) =
        ∫⁻ X, φ ⟨kpInversionLift σ hn w X, kpInversionLift_mem hg X⟩
          ∂(Measure.pi fun _ : InversionRoot w => μF) := by
  intro μF φ
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let U := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace U := kpIntertwiningBorel σ D hn g
  let : BorelSpace U := ⟨rfl⟩
  let e := (kpInversionCoordinates D hn hg).symm.toMeasurableEquiv
  change ∫⁻ a, φ a ∂((Measure.pi fun _ : InversionRoot w => μF).map e) = _
  rw [MeasureTheory.lintegral_map_equiv]
  rfl

end Cover

end Langlands.KazhdanPatterson
