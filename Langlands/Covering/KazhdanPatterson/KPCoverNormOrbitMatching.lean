import Langlands.Covering.KazhdanPatterson.KPCoverNormCongruence
import Langlands.BaseChange.SubgroupCharacter.SubgroupNormOrbitMatching

/-! # Frequency orbits for compact types on split levels of a cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange
open HarmonicAnalysis UnitConjugation Character Set Function Metric _root_.Topology MeasureTheory

universe u v w uX uY uW

local notation "L(" A "," h ")" => OpenAddSubgroup.toAddSubgroup
  (IsUltrametricDist.closedBall_openAddSubgroup A h)
local notation "K(" A "," h "," h' ")" => normUnitCongruence (R := A) (le_of_lt h) h'

section Transport

variable {A G : Type*} [NormedRing A] [IsUltrametricDist A] [Group G] {p : G →* Aˣ}
  (D : LocalSplitData p)
  {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
  (hrK : (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ D.base)

/-- Pull a nonzero slice intertwiner back along the splitting. -/
theorem coverSliceIntertwining {M : Type*} [Group M] [TopologicalSpace M] (f : M →* Aˣ)
    (i : M →* D.base) (hi : Continuous i) (hif : ∀ m, (i m).val = f m)
    (τ : Representation ℂ (coverNormUnit D hr hr₁) X) (σ : Representation ℂ M Y) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let ι := D.lift.comp i
    let hι : Continuous ι := D.isOpenEmbedding_lift.continuous.comp hi
    let K' := coverNormUnit D hr hr₁
    let E := coverNormUnitEquiv D hr hr₁ hrK
    let N := (normUnitOpenSubgroup (A := A) hr hr₁).toSubgroup
    let J := N.comap f
    let J' := K'.comap ι hι
    (∃ T : Representation.IntertwiningMap (τ.comp (compactSliceRestriction K' ι hι))
      (σ.comp J'.toSubgroup.subtype), T ≠ 0) →
    ∃ T : Representation.IntertwiningMap ((τ.comp E.toMonoidHom).comp (subgroupComapHom N f))
      (σ.comp J.subtype), T ≠ 0 := by
  let := D.topology
  have := D.isTopologicalGroup
  intro ι hι K' E N J J' hA
  have hK (x : J) : (E (subgroupComapHom N f x)).val = ι x.val := by
    apply congrArg D.lift
    exact Subtype.ext (hif x.val).symm
  let ψ : J →* J' := J.subtype.codRestrict J'.toSubgroup fun x => by
    change ι x.val ∈ K'
    rw [← hK]
    exact (E _).property
  apply nonzeroIntertwiner_of_restrict ψ (ρ := τ.comp (compactSliceRestriction K' ι hι))
    (σ := σ.comp J'.toSubgroup.subtype) _ _ hA
  · intro x
    exact congrArg τ (Subtype.ext (hK x))
  · intro x
    rfl

/-- Conjugate intersections pull back along the splitting when both levels are small. -/
theorem coverConjugateIntertwining {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hqK : (normUnitCongruence (R := A) hq.le hq₁ : Set Aˣ) ⊆ D.base) (β : Aˣ →* Aˣ) (y : G)
    (hβ : ∀ g, β g = (p y)⁻¹ * g * p y)
    (hconj : ∀ (a : G) (u v : D.base), ‖(u.val : A) - 1‖ ≤ r → ‖(v.val : A) - 1‖ ≤ q →
      v.val = p a * u.val * (p a)⁻¹ → D.lift v = a * D.lift u * a⁻¹)
    (ρ : Representation ℂ (coverNormUnit D hr hr₁) X)
    (σ : Representation ℂ (coverNormUnit D hq hq₁) Y) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let K' := coverNormUnit D hr hr₁
    let L' := coverNormUnit D hq hq₁
    let E₁ := coverNormUnitEquiv D hr hr₁ hrK
    let E₂ := coverNormUnitEquiv D hq hq₁ hqK
    let J' := conjugateIntersection L' K' y
    let φ := β.comp (normUnitOpenSubgroup (A := A) hr hr₁).toSubgroup.subtype
    let N := (normUnitOpenSubgroup (A := A) hq hq₁).toSubgroup
    let J := N.comap φ
    (∃ T : Representation.IntertwiningMap (ρ.comp J'.toSubgroup.subtype)
      (σ.comp (conjugateIntersectionTransport L' K' y)), T ≠ 0) →
    ∃ T : Representation.IntertwiningMap ((ρ.comp E₁.toMonoidHom).comp J.subtype)
      ((σ.comp E₂.toMonoidHom).comp (subgroupComapHom N φ)), T ≠ 0 := by
  let := D.topology
  have := D.isTopologicalGroup
  intro K' L' E₁ E₂ J' φ N J hA
  have hL (x : J) : (E₂ (subgroupComapHom N φ x)).val = y⁻¹ * (E₁ x.val).val * y⁻¹⁻¹ := by
    apply hconj y⁻¹ ⟨x.val.val, hrK x.val.property⟩ ⟨φ x.val, hqK x.property⟩
      x.val.property x.property
    change β x.val.val = p y⁻¹ * x.val.val * (p y⁻¹)⁻¹
    rw [hβ, map_inv, inv_inv]
  let ψ : J →* J' := (E₁.toMonoidHom.comp J.subtype).codRestrict J'.toSubgroup fun x => by
    change y⁻¹ * (E₁ x.val).val * y⁻¹⁻¹ ∈ L'
    rw [← hL]
    exact (E₂ _).property
  apply nonzeroIntertwiner_of_restrict ψ (ρ := ρ.comp J'.toSubgroup.subtype)
    (σ := σ.comp (conjugateIntersectionTransport L' K' y)) _ _ hA
  · intro x
    rfl
  · intro x
    exact congrArg σ (Subtype.ext (hL x))

end Transport

section FixedVector

variable {A W G : Type*} [NormedRing A] [IsUltrametricDist A] [CompleteSpace A]
  [Group G] {p : G →* Aˣ} (D : LocalSplitData p) [AddCommGroup W] [Module ℂ W]

/-- A nonzero vector is fixed by arbitrarily small lifted congruence levels. -/
theorem exists_fixedVector_coverNormUnit (π : Representation ℂ G W)
    (hπ : letI := D.topology; IsSmooth π) (hirr : π.IsIrreducible)
    (ε : ℝ) (hε : 0 < ε) :
    letI := D.topology
    ∃ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1), r ≤ ε ∧
      ∃ _ : (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ D.base,
        fixedVectors π (coverNormUnit D hr hr₁).toSubgroup ≠ ⊥ := by
  let := D.topology
  let : Nontrivial W := CharacterSeparation.nontrivial_of_isIrreducible hirr
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨U, hU⟩ := hπ w
  have hV : Subtype.val '' (D.lift ⁻¹' (U : Set G)) ∈ 𝓝 (1 : Aˣ) :=
    (D.base.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage D.isOpenEmbedding_lift.continuous)).mem_nhds
      ⟨1, show D.lift 1 ∈ U by rw [map_one]; exact U.one_mem, rfl⟩
  obtain ⟨s, hs, hs₁, hsU⟩ := exists_normUnitCongruence_subset hV
  let r := min s ε
  have hr : 0 < r := lt_min hs hε
  have hr₁ : r < 1 := (min_le_left _ _).trans_lt hs₁
  have hrU : ∀ x : Aˣ, ‖(x : A) - 1‖ ≤ r → x ∈ Subtype.val '' (D.lift ⁻¹' (U : Set G)) :=
    fun x hx => hsU (hx.trans (min_le_left _ _))
  have hrK : (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ D.base := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := hrU x hx
    exact k.property
  refine ⟨r, hr, hr₁, min_le_right _ _, hrK, fun h => hw ?_⟩
  have hwJ : w ∈ fixedVectors π (coverNormUnit D hr hr₁).toSubgroup := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨k, hkU, hk⟩ := hrU g.val hg
    have hkg : k = g := Subtype.ext hk
    subst hkg
    exact hU ⟨D.lift k, hkU⟩
  rw [h] at hwJ
  simpa only [Submodule.mem_bot] using hwJ

end FixedVector

section Matching

variable {F : Type u} {A : Type v} {B : Type w}
  [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F] [CharZero F]
  [NormedRing A] [NormedAlgebra F A] [ProperSpace A] [FiniteDimensional F A] [IsUltrametricDist A]
  [NormedRing B] [NormedAlgebra F B] [ProperSpace B] [FiniteDimensional F B] [IsUltrametricDist B]
  [SecondCountableTopology A] [SecondCountableTopology B] [CompactOpenExhaustion A]
  [CompactOpenExhaustion B]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- The projection of an ambient frequency meets the slice frequency orbit when
compact types intertwine on the lifted slice. -/
def CoverSliceNormOrbitMatchingStatement
    {F : Type u} {A : Type v} {B : Type w} [NontriviallyNormedField F] [ProperSpace F]
    [IsUltrametricDist F] [CharZero F] [NormedRing A] [NormedAlgebra F A] [ProperSpace A]
    [FiniteDimensional F A] [IsUltrametricDist A] [NormedRing B] [NormedAlgebra F B] [ProperSpace B]
    [FiniteDimensional F B] [IsUltrametricDist B] [SecondCountableTopology A]
    [SecondCountableTopology B] [CompactOpenExhaustion A] [CompactOpenExhaustion B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] [MeasurableSpace B]
    [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ] {G : Type*} [Group G] {q : G →* Bˣ} (D : LocalSplitData q) (j : A →ₐ[F] B)
    (p : B →+ A) {eA : A → A → ℂ} {eB : B → B → ℂ} (heA : IsSelfDualBicharacter eA)
    (heB : IsSelfDualBicharacter eB) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  Continuous p → (∀ x y, eA (p x) y = eB x (j y)) →
  ∃ εA > (0 : ℝ), ∃ εB > (0 : ℝ),
    ∀ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) (s : ℝ) (hs : 0 < s) (hs₁ : s < 1), r ≤ εA → s ≤ εB →
    ∀ hsK : (normUnitCongruence (R := B) hs.le hs₁ : Set Bˣ) ⊆ D.base,
    let M := K(A, hr, hr₁)
    let K' := coverNormUnit D hs hs₁
    let E := coverNormUnitEquiv D hs hs₁ hsK
    ∀ (i : M →* D.base) (hi : Continuous i),
      (∀ m, (i m).val = Units.map j.toMonoidHom m.val) →
    let ι := D.lift.comp i
    let hι : Continuous ι := D.isOpenEmbedding_lift.continuous.comp hi
    let J := K'.comap ι hι
    ∀ {X : Type uX} {Y : Type uY} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
      [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
      (τ : Representation ℂ K' X) (σ : Representation ℂ M Y),
    IsSmooth τ → IsSmooth σ →
    ∀ (HA : Subgroup Aˣ) (HB : Subgroup Bˣ) (zA : A) (zB : B)
      (OA : Finset (AddChar L(A, hr) ℂ)) (OB : Finset (AddChar L(B, hs) ℂ)),
    (OA : Set (AddChar L(A, hr) ℂ)) = latticeCharacterOrbit heA L(A, hr) HA zA →
    (OB : Set (AddChar L(B, hs) ℂ)) = latticeCharacterOrbit heB L(B, hs) HB zB →
    (∀ (x : L(A, hr)) (k : M), (k.val : A) = NormedSpace.exp (x : A) →
      σ.character k = ∑ χ ∈ OA, χ x) →
    (∀ (x : L(B, hs)) (k : normUnitOpenSubgroup (A := B) hs hs₁),
      (k.val : B) = NormedSpace.exp (x : B) → τ.character (E k) = ∑ χ ∈ OB, χ x) →
    (∃ T : Representation.IntertwiningMap (τ.comp (compactSliceRestriction K' ι hι))
      (σ.comp J.toSubgroup.subtype), T ≠ 0) →
    ∃ y ∈ conjugationCosetOrbit HB (heB.annihilator (L(B, hs) : Set B)) zB,
      p y ∈ conjugationCosetOrbit HA (heA.annihilator (L(A, hr) : Set A)) zA

set_option maxHeartbeats 1200000 in
theorem coverSliceNormOrbitMatching {G : Type*} [Group G] {q : G →* Bˣ} (D : LocalSplitData q) (j : A →ₐ[F] B) (p : B →+ A)
    {eA : A → A → ℂ} {eB : B → B → ℂ} (heA : IsSelfDualBicharacter eA)
    (heB : IsSelfDualBicharacter eB) :
    CoverSliceNormOrbitMatchingStatement.{u, v, w, uX, uY} D j p heA heB := by
  let := D.topology
  have := D.isTopologicalGroup
  intro hp hAdj
  obtain ⟨εA, hεA, εB, hεB, _, _, hMatch⟩ := normOrbitIntertwining (F := F) (A := A) (B := B)
  have hj : Continuous j := j.toLinearMap.continuous_of_finiteDimensional
  have hU : j ⁻¹' eball (0 : B) (NormedSpace.expSeries F B).radius ∈ nhds (0 : A) := by
    apply (isOpen_eball.preimage hj).mem_nhds
    change j 0 ∈ eball 0 _
    rw [map_zero]
    exact mem_eball_self (exponentialPositiveRadius F B)
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.mp hU
  let ε := min (d / 2) εA
  have hε : 0 < ε := lt_min (half_pos hd) hεA
  have hεd : ε < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  refine ⟨ε, hε, εB, hεB, ?_⟩
  intro r hr hr₁ s hs hs₁ hrε hsε hsK M K' E i hi hif ι hι J X Y _ _ _ _ _ _ τ σ hτ hσ
    HA HB zA zB OA OB hOA hOB hσEval hτEval hInt
  let f : M →* Bˣ := (Units.map j.toMonoidHom).comp M.subtype
  let K₀ := normUnitOpenSubgroup (A := B) hs hs₁
  have hf : Continuous f := (hj.units_map j.toMonoidHom).comp continuous_subtype_val
  let τ₀ : Representation ℂ K₀ X := τ.comp E.toMonoidHom
  have hτ₀ := isSmooth_comp E.toMonoidHom E.continuous hτ
  let J₀ := K₀.toSubgroup.comap f
  let g := subgroupComapHom K₀.toSubgroup f
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hJ₀ : IsOpen (J₀ : Set M) := K₀.isOpen.preimage hf
  let : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence hr.le hr₁)
  let : CompactSpace J₀ := isCompact_iff_compactSpace.mp (J₀.isClosed_of_isOpen hJ₀).isCompact
  have hInt₀ := coverSliceIntertwining D hs hs₁ hsK f i hi hif τ σ hInt
  have hFlip := nonzeroCompactIntertwiner_reverse (τ₀.comp g) (σ.comp J₀.subtype)
    (isSmooth_comp g hg hτ₀) (isSmooth_comp J₀.subtype continuous_subtype_val hσ) hInt₀
  have hjSat (x : A) (hx : x ∈ L(A, hr)) : ∃ b : B ≃ₐ[F] B,
      ∃ y ∈ eball 0 (NormedSpace.expSeries F B).radius, b y = j x :=
    ⟨AlgEquiv.refl, j x, hdU (closedBall_subset_ball (hrε.trans_lt hεd) hx), rfl⟩
  obtain ⟨y, hy, x, hx, hEq⟩ := hMatch r hr hr₁ s hs hs₁ (hrε.trans (min_le_right _ _)) hsε j hjSat
    p hp heA heB hAdj σ τ₀ hσ hτ₀ HA HB zA zB OA OB hOA hOB hσEval hτEval hFlip
  exact ⟨y, hy, hEq.symm ▸ hx⟩

end Matching

section Conjugate

variable {F : Type u} {A : Type v}
  [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F] [CharZero F]
  [NormedRing A] [NormedAlgebra F A] [ProperSpace A] [FiniteDimensional F A] [IsUltrametricDist A]
  [SecondCountableTopology A] [CompactOpenExhaustion A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- Conjugate intertwining of two split levels implies intersection of the
frequency orbits after conjugation downstairs. -/
def CoverConjugateNormOrbitMatchingStatement
    {F : Type u} {A : Type v} [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
    [CharZero F] [NormedRing A] [NormedAlgebra F A] [ProperSpace A] [FiniteDimensional F A]
    [IsUltrametricDist A] [SecondCountableTopology A] [CompactOpenExhaustion A] [MeasurableSpace A]
    [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] {G : Type*} [Group G] {q : G →* Aˣ} (D : LocalSplitData q) {e : A → A → ℂ}
    (he : IsSelfDualBicharacter e) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  HasSmallLiftConjugation D →
  ∃ ε > (0 : ℝ), ∀ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) (s : ℝ) (hs : 0 < s) (hs₁ : s < 1),
    r ≤ ε → s ≤ ε →
    ∀ (hrK : (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ D.base)
      (hsK : (normUnitCongruence (R := A) hs.le hs₁ : Set Aˣ) ⊆ D.base)
      (y : G) (γ : A ≃ₐ[F] A),
    (∀ g : Aˣ, Units.map γ.symm.toMonoidHom g = (q y)⁻¹ * g * q y) →
    (∀ x z, e (γ x) (γ z) = e x z) →
    let K₁ := normUnitOpenSubgroup (A := A) hr hr₁
    let H₁ := normUnitOpenSubgroup (A := A) hs hs₁
    let K' := coverNormUnit D hr hr₁
    let H' := coverNormUnit D hs hs₁
    let EK := coverNormUnitEquiv D hr hr₁ hrK
    let EH := coverNormUnitEquiv D hs hs₁ hsK
    let J := conjugateIntersection H' K' y
    ∀ {X : Type uX} {Y : Type uY} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
      [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
      (ρ : Representation ℂ K' X) (σ : Representation ℂ H' Y),
    IsSmooth ρ → IsSmooth σ →
    ∀ (B₁ B₂ : Subgroup Aˣ) (z₁ z₂ : A)
      (O₁ : Finset (AddChar L(A, hr) ℂ)) (O₂ : Finset (AddChar L(A, hs) ℂ)),
    (O₁ : Set (AddChar L(A, hr) ℂ)) = latticeCharacterOrbit he L(A, hr) B₁ z₁ →
    (O₂ : Set (AddChar L(A, hs) ℂ)) = latticeCharacterOrbit he L(A, hs) B₂ z₂ →
    (∀ (x : L(A, hr)) (k : K₁), (k.val : A) = NormedSpace.exp (x : A) →
      ρ.character (EK k) = ∑ χ ∈ O₁, χ x) →
    (∀ (x : L(A, hs)) (k : H₁), (k.val : A) = NormedSpace.exp (x : A) →
      σ.character (EH k) = ∑ χ ∈ O₂, χ x) →
    (∃ T : Representation.IntertwiningMap (ρ.comp J.toSubgroup.subtype)
      (σ.comp (conjugateIntersectionTransport H' K' y)), T ≠ 0) →
    ∃ x ∈ conjugationCosetOrbit B₂ (he.annihilator (L(A, hs) : Set A)) z₂,
      γ x ∈ conjugationCosetOrbit B₁ (he.annihilator (L(A, hr) : Set A)) z₁

set_option maxHeartbeats 1100000 in
theorem coverConjugateNormOrbitMatching {G : Type*} [Group G] {q : G →* Aˣ} (D : LocalSplitData q) {e : A → A → ℂ}
    (he : IsSelfDualBicharacter e) :
    CoverConjugateNormOrbitMatchingStatement.{u, v, uX, uY} (F := F) D he := by
  let := D.topology
  have := D.isTopologicalGroup
  rintro ⟨δ, hδ, hconj⟩
  obtain ⟨ε₁, hε₁, ε₂, hε₂, hConv, _, hMatch⟩ := normOrbitIntertwining (F := F) (A := A) (B := A)
  refine ⟨min δ (min ε₁ ε₂), lt_min hδ (lt_min hε₁ hε₂), ?_⟩
  intro r hr hr₁ s hs hs₁ hrε hsε hrK hsK y γ hγ hInvariant K₁ H₁ K' H' EK EH J
    X Y _ _ _ _ _ _ ρ σ hρ hσ B₁ B₂ z₁ z₂ O₁ O₂ hO₁ hO₂ hρEval hσEval hInt
  have hrε₁ := hrε.trans ((min_le_right _ _).trans (min_le_left ε₁ ε₂))
  have hsε₂ := hsε.trans ((min_le_right _ _).trans (min_le_right ε₁ ε₂))
  let β := Units.map γ.symm.toMonoidHom
  let ρ₀ : Representation ℂ K₁ X := ρ.comp EK.toMonoidHom
  let σ₀ : Representation ℂ H₁ Y := σ.comp EH.toMonoidHom
  have hρ₀ := isSmooth_comp EK.toMonoidHom EK.continuous hρ
  have hσ₀ := isSmooth_comp EH.toMonoidHom EH.continuous hσ
  have hγSat (x : A) (hx : x ∈ L(A, hr)) : ∃ g : A ≃ₐ[F] A,
      ∃ z ∈ eball 0 (NormedSpace.expSeries F A).radius, g z = γ.symm x :=
    ⟨γ.symm, x, hConv (closedBall_subset_closedBall hrε₁ hx), rfl⟩
  have hAdj (x z : A) : e (γ x) z = e x (γ.symm z) := by
    simpa only [γ.apply_symm_apply] using hInvariant x (γ.symm z)
  have hInt₀ := coverConjugateIntertwining D hr hr₁ hrK hs hs₁ hsK β y hγ
    (fun a u v hu hv => hconj a u v (hu.trans (hrε.trans (min_le_left _ _)))
      (hv.trans (hsε.trans (min_le_left _ _)))) ρ σ hInt
  obtain ⟨z, hz, x, hx, hEq⟩ := hMatch r hr hr₁ s hs hs₁ hrε₁ hsε₂ γ.symm.toAlgHom hγSat
    γ.toLinearMap.toAddMonoidHom γ.toLinearMap.continuous_of_finiteDimensional he he hAdj
    ρ₀ σ₀ hρ₀ hσ₀ B₁ B₂ z₁ z₂ O₁ O₂ hO₁ hO₂ hρEval hσEval hInt₀
  exact ⟨z, hz, hEq.symm ▸ hx⟩

/-- Fixed vectors over a conjugate intersection force a frequency in a conjugate
dual lattice. -/
def CoverConjugateNormFixedOrbitStatement
    {F : Type u} {A : Type v} [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
    [CharZero F] [NormedRing A] [NormedAlgebra F A] [ProperSpace A] [FiniteDimensional F A]
    [IsUltrametricDist A] [SecondCountableTopology A] [CompactOpenExhaustion A] [MeasurableSpace A]
    [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] {G : Type*} [Group G] {q : G →* Aˣ} (D : LocalSplitData q) {e : A → A → ℂ}
    (he : IsSelfDualBicharacter e) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  HasSmallLiftConjugation D →
  ∃ ε > (0 : ℝ), ∀ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) (s : ℝ) (hs : 0 < s) (hs₁ : s < 1),
    r ≤ ε → s ≤ ε →
    ∀ (hrK : (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ D.base)
      (_ : (normUnitCongruence (R := A) hs.le hs₁ : Set Aˣ) ⊆ D.base)
      (y : G) (γ : A ≃ₐ[F] A),
    (∀ g : Aˣ, Units.map γ.symm.toMonoidHom g = (q y)⁻¹ * g * q y) →
    (∀ x z, e (γ x) (γ z) = e x z) →
    let K₁ := normUnitOpenSubgroup (A := A) hr hr₁
    let K' := coverNormUnit D hr hr₁
    let H' := coverNormUnit D hs hs₁
    let EK := coverNormUnitEquiv D hr hr₁ hrK
    let J := conjugateIntersection H' K' y
    ∀ {X : Type uX} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
      (ρ : Representation ℂ K' X),
    IsSmooth ρ → ∀ (B : Subgroup Aˣ) (z : A) (O : Finset (AddChar L(A, hr) ℂ)),
    (O : Set (AddChar L(A, hr) ℂ)) = latticeCharacterOrbit he L(A, hr) B z →
    (∀ (x : L(A, hr)) (k : K₁), (k.val : A) = NormedSpace.exp (x : A) →
      ρ.character (EK k) = ∑ χ ∈ O, χ x) →
    fixedVectors ρ J.toSubgroup ≠ ⊥ →
    ∃ x ∈ he.annihilator (L(A, hs) : Set A),
      γ x ∈ conjugationCosetOrbit B (he.annihilator (L(A, hr) : Set A)) z

set_option maxHeartbeats 1100000 in
theorem coverConjugateNormFixedOrbit {G : Type*} [Group G] {q : G →* Aˣ} (D : LocalSplitData q) {e : A → A → ℂ}
    (he : IsSelfDualBicharacter e) :
    CoverConjugateNormFixedOrbitStatement.{u, v, uX} (F := F) D he := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro hconj
  obtain ⟨ε, hε, hMatch⟩ := coverConjugateNormOrbitMatching.{u, v, uX, 0} (F := F) D he hconj
  refine ⟨ε, hε, ?_⟩
  intro r hr hr₁ s hs hs₁ hrε hsε hrK hsK y γ hγ hInvariant K₁ K' H' EK J X _ _ _ ρ hρ B z O hO
    hEval hFix
  let σ := Representation.trivial ℂ H' ℂ
  have hσ : IsSmooth σ := fun _ => ⟨⊤, fun _ => rfl⟩
  let : IsTopologicalGroup K' := inferInstanceAs (IsTopologicalGroup K'.toSubgroup)
  let : IsTopologicalGroup J := inferInstanceAs (IsTopologicalGroup J.toSubgroup)
  let : CompactSpace K' := isCompact_iff_compactSpace.mp (isCompact_coverNormUnit D hr hr₁ hrK)
  let : CompactSpace J := isCompact_iff_compactSpace.mp J.isClosed.isCompact
  let : MeasurableSpace J := borel J
  let : BorelSpace J := ⟨rfl⟩
  let σ' : Representation ℂ J ℂ := σ.comp (conjugateIntersectionTransport H' K' y)
  have hσ' : IsSmooth σ' := fun _ => ⟨⊤, fun _ => rfl⟩
  have hρ' := isSmooth_comp J.toSubgroup.subtype continuous_subtype_val hρ
  have hInt := nonzeroCompactIntertwiner_reverse σ' (ρ.comp J.toSubgroup.subtype) hσ' hρ'
    (nonzeroTrivialIntertwiner_of_fixedVectors ρ J.toSubgroup hFix)
  let O₀ : Finset (AddChar L(A, hs) ℂ) := {latticeAddChar he L(A, hs) 0}
  have hO₀ : (O₀ : Set (AddChar L(A, hs) ℂ)) = latticeCharacterOrbit he L(A, hs) ⊥ 0 := by
    ext χ
    simp [O₀, latticeCharacterOrbit, conjugationHomeomorph_apply]
  have hEval₀ (x : L(A, hs)) (k : normUnitOpenSubgroup (A := A) hs hs₁)
      (_ : (k.val : A) = NormedSpace.exp (x : A)) :
      Representation.character σ (coverNormUnitEquiv D hs hs₁ hsK k) = ∑ χ ∈ O₀, χ x := by
    rw [Finset.sum_singleton, latticeAddChar_apply, he.map_zero_right]
    change LinearMap.trace ℂ ℂ LinearMap.id = 1
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  obtain ⟨x, hx, hxγ⟩ := hMatch r hr hr₁ s hs hs₁ hrε hsε hrK hsK y γ hγ hInvariant ρ σ hρ hσ
    B ⊥ z 0 O O₀ hO hO₀ hEval hEval₀ hInt
  refine ⟨x, ?_, hxγ⟩
  obtain ⟨k, _, a, ha, rfl⟩ := hx
  simpa only [conjugationHomeomorph_apply, mul_zero, zero_mul, zero_add] using ha

end Conjugate

end Langlands.KazhdanPatterson
