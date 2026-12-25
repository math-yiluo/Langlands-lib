import Langlands.Stabilization.Conventions.OrbitalComparison
import Langlands.Stabilization.Conventions.ArchOrbitalProof
import Langlands.Analysis.Local.QuotientOrbitalInStages
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Quotient measure and orbital normalization in the full Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Stabilization.Conventions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula TraceFormula.Local
open HarmonicAnalysis QuotientIntegration Langlands.Stabilization.Geometric
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H Z : Subgroup G} {dg : Measure G} [dg.IsHaarMeasure]

private theorem projection_count (h : H ≤ Z)
    (m : OrbitMeasure dg H) (n : OrbitMeasure dg Z) (c : Components h m n) :
    m.ν.map (leftQuotientProjection h) = (componentIndex H Z : ℝ≥0∞) • n.ν := by
  have : Finite (LeftQuotient (H.subgroupOf Z)) := c.finite
  have hcount : Measure.count (Set.univ : Set (LeftQuotient (H.subgroupOf Z))) =
      (componentIndex H Z : ℝ≥0∞) := by
    rw [Measure.count_univ, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
    rfl
  rw [← hcount]
  exact IsCompatible.map_leftQuotientProjection h n.closed m.closed c.transport
    n.compat m.compat c.count (by rw [hcount]; exact ENNReal.natCast_ne_top _)

private theorem divide_projection (h : H ≤ Z) (m : OrbitMeasure dg H)
    (n : OrbitMeasure dg Z) (c : Components h m n) (φ : LeftQuotient Z → ℂ) :
    (componentIndex H Z : ℂ)⁻¹ * (∫ q, φ q ∂m.ν.map (leftQuotientProjection h)) =
      ∫ q, φ q ∂n.ν := by
  have : Finite (LeftQuotient (H.subgroupOf Z)) := c.finite
  have : Nonempty (LeftQuotient (H.subgroupOf Z)) := ⟨leftQuotientMap _ 1⟩
  have hk : (componentIndex H Z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [projection_count h m n c, integral_smul_measure, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_natCast, inv_mul_cancel_left₀ hk]

private theorem orbit_zero (B : TwistedSpace G G) (hB : B.IsTopological) (p : G)
    (h : H ≤ B.centralizer p) (m : OrbitMeasure dg H)
    (n : OrbitMeasure dg (B.centralizer p)) (c : Components h m n)
    (ω : G →* ℂˣ) (hω : Continuous (fun g => (ω g : ℂ))) (f : G → ℂ) (hf : Continuous f)
    (hZ : ¬ B.centralizer p ≤ ω.ker) : orbital B p h m ω f = 0 := by
  by_cases hH : H ≤ ω.ker
  · let Z := B.centralizer p
    let φ := weightedOrbit B p h ω f
    have hφ : Continuous φ := by
      have hc : Continuous (fun x => B.conj x p) :=
        hB.continuous_right.comp
          ((hB.continuous_left.comp (continuous_inv.prodMk continuous_const)).prodMk continuous_id)
      apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
      unfold φ
      rw [weightedOrbit, dite_eq_left hH]
      exact hω.mul (hf.comp hc)
    change (∫ q, φ q ∂m.ν) = 0
    by_cases hi : Integrable φ m.ν
    · have : LocallyCompactSpace (B.centralizer p) := n.closed.locallyCompactSpace
      have : SecondCountableTopology (B.centralizer p) :=
        TopologicalSpace.Subtype.secondCountableTopology (Z : Set G)
      have : SecondCountableTopology (LeftQuotient (B.centralizer p)) :=
        _root_.Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap Z)
      have : LocallyCompactSpace (LeftQuotient (B.centralizer p)) :=
        leftQuotient_locallyCompactSpace Z
      have : Measure.Regular n.ν := n.compat.regular
      have hzero (g : G) : (0 : ℂ) =
          ∫ q, φ (relativeLeftQuotientMap H Z g q) ∂Measure.count := by
        let ψ := fun q => φ (relativeLeftQuotientMap H Z g q)
        by_contra hne
        apply hZ
        intro z hz
        let a : Z := ⟨z, hz⟩
        let r := rightTranslate (H.subgroupOf Z) a
        have ht (q) : ψ (r q) = (ω z : ℂ) * ψ q := by
          induction q using Quotient.inductionOn with
          | h x =>
            change φ (leftQuotientMap H ((x.val * z) * g)) =
              (ω z : ℂ) * φ (leftQuotientMap H (x.val * g))
            have hx : B.conj x.val p = p := x.property
            have hz' : B.conj z p = p := hz
            simp only [φ, weightedOrbit, dite_eq_left hH, leftQuotientMap_apply, descend_mk,
              B.conj_mul, hx, hz', map_mul, Units.val_mul]
            ring
        have he : (∫ q, ψ (r q) ∂Measure.count) = ∫ q, ψ q ∂Measure.count :=
          MeasurePreserving.integral_comp' (f := r.toMeasurableEquiv)
            (c.count.right_invariant a) ψ
        simp_rw [ht, integral_const_mul] at he
        exact Units.ext (mul_right_cancel₀ (Ne.symm hne) (he.trans (one_mul _).symm))
      exact (IsCompatible.integral_in_stages m.closed n.closed h c.transport.map_eq
        m.compat n.compat c.count φ hφ.stronglyMeasurable hi (fun _ => 0) hzero).trans
          (integral_zero _ _)
    · exact integral_undef hi
  · simp [orbital, weightedOrbit, hH]

private theorem orbit_index (B : TwistedSpace G G) (hB : B.IsTopological) (p : G)
    (h : H ≤ B.centralizer p) (m : OrbitMeasure dg H)
    (n : OrbitMeasure dg (B.centralizer p)) (c : Components h m n)
    (ω : G →* ℂˣ) (hω : Continuous (fun g => (ω g : ℂ))) (f : G → ℂ) (hf : Continuous f) :
    (componentIndex H (B.centralizer p) : ℂ)⁻¹ * orbital B p h m ω f =
      orbital B p le_rfl n ω f := by
  by_cases hZ : B.centralizer p ≤ ω.ker
  · have hconj : Continuous (fun x => B.conj x p) :=
      hB.continuous_right.comp
        ((hB.continuous_left.comp (continuous_inv.prodMk continuous_const)).prodMk continuous_id)
    have hcont : Continuous (weightedOrbit B p le_rfl ω f) := by
      apply (leftQuotient_isOpenQuotientMap (B.centralizer p)).isQuotientMap.continuous_iff.mpr
      rw [weightedOrbit, dite_eq_left hZ]
      exact hω.mul (hf.comp hconj)
    have hpull : weightedOrbit B p h ω f =
        fun q => weightedOrbit B p le_rfl ω f (leftQuotientProjection h q) := by
      rw [weightedOrbit, dite_eq_left (h.trans hZ), weightedOrbit, dite_eq_left hZ]
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    unfold orbital
    rw [hpull, ← integral_map (continuous_leftQuotientProjection h).measurable.aemeasurable
      hcont.aestronglyMeasurable]
    exact divide_projection h m n c _
  · rw [orbit_zero B hB p h m n c ω hω f hf hZ, mul_zero]
    simp [orbital, weightedOrbit, hZ]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [dg.IsHaarMeasure] in
private theorem raw_projection (B : TwistedSpace G G) (hB : B.IsTopological)
    (p : G) (h : H ≤ B.centralizer p) (m : OrbitMeasure dg H)
    {A : Type*} [FunLike A G G] [MonoidHomClass A G G]
    (α : A) (he : ∀ x, B.conj x p = x⁻¹ * p * α x)
    (j : H ≤ twistedCentralizer α p) (f : G → ℂ) (hf : Continuous f) :
    orbital B p h m 1 f =
      twistedOrbitalIntegral α p (m.ν.map (leftQuotientProjection j)) f := by
  have hcont : Continuous (twistedOrbitFunction α p f) := by
    apply (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr
    have hc : Continuous (fun x => B.conj x p) :=
      hB.continuous_right.comp
        ((hB.continuous_left.comp (continuous_inv.prodMk continuous_const)).prodMk continuous_id)
    simp_rw [he] at hc
    exact hf.comp hc
  unfold orbital twistedOrbitalIntegral
  rw [integral_map (continuous_leftQuotientProjection j).measurable.aemeasurable
    hcont.aestronglyMeasurable]
  have hω : H ≤ (1 : G →* ℂˣ).ker := fun _ _ => rfl
  rw [weightedOrbit, dite_eq_left hω]
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h x =>
    change (1 : ℂ) * f (B.conj x p) = f (x⁻¹ * p * α x)
    rw [one_mul, he]

end

private theorem weight_zero (v : Unit → Fin 0 → ℝ) :
    Weighted.arthurWeight volume v = 1 := by
  have hr : Set.range v = Set.univ := Set.eq_univ_of_forall fun x =>
    ⟨(), Subsingleton.elim _ _⟩
  rw [Weighted.arthurWeight, hr, convexHull_univ,
    Measure.real, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
  simp

section Discriminant
variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [CharZero F] in
/-- At the identity twist the differential is the adjoint action, so the shifted
trailing coefficient is the ordinary generalized Weyl discriminant. -/
private theorem chart_refl (hG : IsConnectedReductive G) (x : rationalPoints G) :
    chartDiscriminant (Iso.refl G) x = weylDiscriminant hG x := by
  have h : adjointDifferential (Iso.refl G) x =
      adjoint G F (CartesianMonoidalCategory.toUnit _ ≫ x) := by
    unfold adjointDifferential adjointAt
    rw [Iso.trans_hom, Iso.refl_hom, Category.id_comp]
    exact LinearMap.ext (Lie.targetMapLinear_innerIso G x F)
  unfold chartDiscriminant
  rw [h]
  rfl

/-- At a twisted semisimple point the normalized square root of the shifted trailing
coefficient is `sqrtDiscriminant`. -/
private theorem sqrt_chart [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hG : IsConnectedReductive G) {θ : G ≅ G} (hθ : FiniteGeometricOuterOrder θ)
    {s : rationalPoints G} (hs : TwistedSemisimple θ s) :
    (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (chartDiscriminant θ s)) : ℂ) =
      sqrtDiscriminant θ s := by
  rw [(ArchOrbital.discriminant hG hθ hs).1]
  rfl

end Discriminant

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

private theorem full_eq (hG : IsConnectedReductive G) (K : Subgroup (rationalPoints G))
    (hc : IsCompact (K : Set (rationalPoints G))) (ho : IsOpen (K : Set (rationalPoints G)))
    (θ : G ≅ G) (hθ : FiniteGeometricOuterOrder θ) {p : rationalPoints G}
    (S : SemisimpleModel θ p) {dg : Measure (rationalPoints G)}
    (m : OrbitMeasure dg (neutralPoints S.i)) (ω : rationalPoints G →* ℂˣ)
    (f : SchwartzBruhat (rationalPoints G)) :
    fullSemisimpleJ hG θ hθ K hc ho S m ω f =
      sqrtDiscriminant θ p * orbital (rationalTwist θ) p
        (schemeCentralizer G θ p S.Z S.i S.represents).2.1 m ω f := by
  unfold fullSemisimpleJ ParabolicHeights.semisimpleJ orbital
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h x =>
    unfold ParabolicHeights.density ParabolicHeights.orbitWeight
    rw [descend_mk, weight_zero, Complex.ofReal_one, mul_one]
    rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem id_outer (G : GroupScheme (Spec (CommRingCat.of F))) :
    FiniteGeometricOuterOrder (Iso.refl G) := by
  refine ⟨1, Nat.one_pos, 1, ?_⟩
  simp only [Function.iterate_one, Iso.refl_trans]
  apply Iso.ext
  rw [innerIso_one_hom, Functor.mapIso_hom, Iso.refl_hom, CategoryTheory.Functor.map_id]

end

set_option maxHeartbeats 800000 in
theorem orbitalComparison : OrbitalComparisonStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ hG K hc ho
  refine ⟨?_, ?_, id_outer G, ?_⟩
  · intro θ hθ p S dg _ m ω hω f B H Z h J d k
    have hd : d = sqrtDiscriminant θ p := sqrt_chart hG hθ S.semisimple
    have hJ : J = d * orbital B p h m ω f :=
      (full_eq hG K hc ho θ hθ S m ω f).trans (by rw [hd])
    obtain ⟨e⟩ := (schemeCentralizer G θ p S.Z S.i S.represents).2.2
    refine ⟨hJ, Nat.card_congr e, ?_⟩
    intro n c
    obtain ⟨c⟩ := c
    have hB : B.IsTopological := rationalTwist_isTopological θ
    have hf := SchwartzBruhat.continuous f
    have hi : (k : ℂ)⁻¹ * J = d * orbital B p le_rfl n ω f := by
      rw [hJ, mul_left_comm]
      exact congrArg (d * ·) (orbit_index B hB p h m n c ω hω f hf)
    refine ⟨projection_count h m n c, ?_, hi, ?_⟩
    · intro hn
      rw [hJ, orbit_zero B hB p h m n c ω hω f hf hn, mul_zero]
    · intro hω'
      rw [hi, hω']
      have ht : Z ≤ (1 : rationalPoints G →* ℂˣ).ker := fun _ _ => rfl
      unfold orbital twistedOrbitalIntegral
      congr 1
      rw [weightedOrbit, dite_eq_left ht]
      apply integral_congr_ae
      filter_upwards with q
      induction q using Quotient.inductionOn with
      | h x =>
        change (1 : ℂ) * f (B.conj x p) = f (B.conj x p)
        rw [one_mul]
  · intro θ D h p f J
    have hJ : J = D.normalized h p f :=
      full_eq hG K hc ho θ D.finiteOrder (D.model p).toSemisimpleModel (D.neutral p) D.ω f
    exact ⟨hJ, (congrArg ((D.index p : ℂ)⁻¹ * ·) hJ).trans
      (D.inv_index_mul_normalized centralizerIndex h p f)⟩
  · intro p S dg _ m Z k d
    let B := rationalTwist (Iso.refl G)
    have he (x) : B.conj x p = x⁻¹ * p * (MonoidHom.id (rationalPoints G)) x := by
      change x⁻¹ * p * (x ≫ (Iso.refl G).hom.hom.hom) = x⁻¹ * p * x
      rw [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]
    have h : neutralPoints S.i ≤ B.centralizer p :=
      (schemeCentralizer G _ _ S.Z S.i S.represents).2.1
    have j : neutralPoints S.i ≤ Z := by
      intro x hx
      change x⁻¹ * p * (MonoidHom.id (rationalPoints G)) x = p
      rw [← he]
      exact h hx
    refine ⟨j, ?_⟩
    intro f J
    have hd : d = sqrtDiscriminant (Iso.refl G) p := by
      unfold d
      rw [← chart_refl hG p]
      exact sqrt_chart hG (id_outer G) S.semisimple
    have hJ : J = d * orbitalIntegral p (m.ν.map (leftQuotientProjection j)) f := by
      rw [hd]
      exact (full_eq hG K hc ho _ (id_outer G) S m 1 f).trans
        (congrArg (sqrtDiscriminant (Iso.refl G) p * ·) (raw_projection B
          (rationalTwist_isTopological _) p h m _ he j f (SchwartzBruhat.continuous f)))
    refine ⟨hJ, ?_⟩
    intro n c
    obtain ⟨c⟩ := c
    rw [hJ, mul_left_comm]
    exact congrArg (d * ·) (divide_projection j m n c (twistedOrbitFunction
      (MonoidHom.id (rationalPoints G)) p f))

end Langlands.Stabilization.Conventions
