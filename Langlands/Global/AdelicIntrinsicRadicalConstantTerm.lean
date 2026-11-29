import Langlands.Global.AdelicNestedNormalizedPairing
import Langlands.Global.AdelicNestedRadicalHaar

/-! # Constant terms of normalized outer Levi restrictions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicSubgroupPoints PositiveRealTorus
  AdelicSiegelFactors LeftCosetSpace.Semidirect
open EisensteinConstantTerm (normalizedRationalQuotientHaarMeasure_eq_quotientMeasure)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M Q
local notation "j" => (fam.l Q ≫ fam.p Q)
local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local notation "rad[" f "," J "]" => SubgroupFunctor.range ((f).iU J ≫ (f).p J)
local notation "Nₒ" => adelicPoints F G rad[fam,Q]
local notation "Nᵢ" => adelicPoints F G rad[fam,I]
local notation "U" => adelicPoints F M rad[low,L]
local notation "Γᵢ" => AdelicSubgroupPoints.rationalSubgroup F G rad[fam,I]
local notation "Γᵤ" => AdelicSubgroupPoints.rationalSubgroup F M rad[low,L]
local notation "dᵢ" => isDiscrete_rationalSubgroup F G rad[fam,I]
local notation "dᵤ" => isDiscrete_rationalSubgroup F M rad[low,L]
local notation "du" => normalizedRationalQuotientHaarMeasure F M rad[low,L]

private theorem representative_eval {H : Type} [Group H] (Γ : Subgroup H) (f : H → ℂ)
    (hf : ∀ r : Γ, ∀ x, f (r.val * x) = f x) (x : H) :
    f (LeftCosetSpace.mk Γ x).out = f x :=
  LeftCosetSpace.out_mk_of_invariant Γ f (fun r hr => hf ⟨r, hr⟩) x

private theorem continuous_representative_eval {H : Type} [Group H] [TopologicalSpace H]
    (Γ : Subgroup H) (f : H → ℂ) (hf : ∀ r : Γ, ∀ x, f (r.val * x) = f x)
    (hc : Continuous f) : Continuous (fun q : LeftCosetSpace Γ => f q.out) := by
  apply (LeftCosetSpace.continuous_iff Γ).mpr
  simpa only [Function.comp_def, representative_eval Γ f hf] using hc

private local instance outerRadicalClosed : IsClosed (Nₒ : Set A) :=
  isClosed_adelicPoints_range F G (fam.iU Q ≫ fam.p Q)
private local instance innerRadicalClosed : IsClosed (Nᵢ : Set A) :=
  isClosed_adelicPoints_range F G (fam.iU I ≫ fam.p I)
private local instance intrinsicRadicalClosed : IsClosed (U : Set (AdelicGroupPoints F M)) :=
  isClosed_adelicPoints_range F M ((low).iU L ≫ (low).p L)

/-- The ambient inner constant term of an outer-radical invariant function is the
intrinsic radical average in the outer Levi. -/
def IntrinsicRadicalConstantTermStatement : Prop :=
  ∀ f : A → ℂ, Continuous f →
    (∀ (r : Γᵢ) (g : A), f (r.val.val * g) = f g) →
    (∀ (n : Nₒ) (g : A), f (n.val * g) = f g) →
    ∀ g : A, fam.constantTerm I f g =
      ∫ q : LeftCosetSpace Γᵤ, f (map F M G j (q.out : U).val * g) ∂du

set_option maxHeartbeats 4500000 in
theorem intrinsicRadicalConstantTerm : fam.IntrinsicRadicalConstantTermStatement hIQ := by
  intro f hfc hfInv hfOuter g
  obtain ⟨d⟩ := fam.nestedRadicalSplit I Q hIQ
  obtain ⟨c⟩ := fam.nestedRadicalCoordinates d
  obtain ⟨e, he, hLat, hp⟩ := fam.intrinsicRadicalHaar d hIQ
  let w := d.complementHom fam
  let W := adelicPoints F G (SubgroupFunctor.range w)
  let ΓW := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range w)
  let ΓN := AdelicSubgroupPoints.rationalSubgroup F G rad[fam,Q]
  let dW := isDiscrete_rationalSubgroup F G (SubgroupFunctor.range w)
  let dN := isDiscrete_rationalSubgroup F G rad[fam,Q]
  let DN := LeftCosetSpace.fundamentalDomain ΓN dN
  let DW := LeftCosetSpace.fundamentalDomain ΓW dW
  let DI := LeftCosetSpace.fundamentalDomain Γᵢ dᵢ
  let : IsAffine d.W.X.left := isAffine_left_of_isClosedSubgroup F w (d.complement_closed fam)
  let : IsClosedImmersion w.hom.hom.left := d.complement_closed fam
  let : IsClosed (W : Set A) := isClosed_adelicPoints_range F G w
  let μW := normalizedHaarMeasure F G (SubgroupFunctor.range w)
  let μN := normalizedHaarMeasure F G rad[fam,Q]
  let μI := normalizedHaarMeasure F G rad[fam,I]
  let μU := normalizedHaarMeasure F M rad[low,L]
  let : CompactSpace (LeftCosetSpace ΓW) := d.compactSpace_complementQuotient fam
  let : CompactSpace (LeftCosetSpace ΓN) := fam.compactSpace_radicalRationalQuotient Q
  let : CompactSpace (LeftCosetSpace Γᵢ) := fam.compactSpace_radicalRationalQuotient I
  let : BorelSpace (LeftCosetSpace ΓW) := rationalQuotientBorelSpace F G (SubgroupFunctor.range w)
  let : BorelSpace (LeftCosetSpace Γᵢ) := rationalQuotientBorelSpace F G rad[fam,I]
  let : μW.IsHaarMeasure := isHaarMeasure_normalizedHaarMeasure (SubgroupFunctor.range w)
  let : μN.IsHaarMeasure := isHaarMeasure_normalizedHaarMeasure rad[fam,Q]
  let : μI.IsHaarMeasure := isHaarMeasure_normalizedHaarMeasure rad[fam,I]
  let i := c.normal
  let l := c.sectionHom
  let p := c.projection
  let hΔN : IsDiscrete ((Γᵢ).comap i : Set Nₒ) := c.normal_principal.symm ▸ dN
  let Φ := prodHomeomorph i l p c.section_projection c.kernel c.projection_normal
    c.normal_embedding c.section_continuous c.projection_continuous
  have hμ : μI = (μN.prod μW).map Φ := (fam.nestedRadicalHaar d c).map_eq.symm
  let fI (n : Nᵢ) := f (n.val * g)
  have hCI : Continuous fI := hfc.comp (continuous_subtype_val.mul_const g)
  have hInvI (r : Γᵢ) (n : Nᵢ) : fI (r.val * n) = fI n := by
    change f (r.val.val * n.val * g) = f (n.val * g)
    rw [mul_assoc, hfInv]
  let qI := normalizedRationalQuotientHaarMeasure F G rad[fam,I]
  let : IsProbabilityMeasure qI := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G rad[fam,I]
  have hCqI := continuous_representative_eval Γᵢ fI hInvI hCI
  have hIqI : Integrable (fun q : LeftCosetSpace Γᵢ => fI q.out) qI :=
    hCqI.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIdom : IntegrableOn fI DI μI := by
    have hq := hIqI
    rw [show qI = _ from normalizedRationalQuotientHaarMeasure_eq_quotientMeasure rad[fam,I]] at hq
    have hh := (LeftCosetSpace.integrable_quotientMeasure_iff Γᵢ μI DI _ hq.aestronglyMeasurable).mp hq
    exact hh.congr (Filter.Eventually.of_forall fun n => representative_eval Γᵢ fI hInvI n)
  have hSplit := integral_fundamentalDomain_split i l p c.section_projection c.kernel c.projection_normal
    c.normal_embedding c.section_continuous c.projection_continuous ΓW dW Γᵢ dᵢ hΔN
    c.section_principal c.projection_principal μN μW μI hμ fI hInvI hIdom
  have hDN : LeftCosetSpace.fundamentalDomain ((Γᵢ).comap i) hΔN = DN := by
    congr 1
    exact c.normal_principal
  rw [hDN] at hSplit
  let fW (m : W) := f (m.val * g)
  have hInner (m : W) : (∫ n in DN, fI (i n * l m) ∂μN) = fW m := by
    have heq (n : Nₒ) : fI (i n * l m) = fW m := by
      change f ((i n).val * (l m).val * g) = _
      rw [c.normal_coe, c.section_coe, mul_assoc, hfOuter]
    simp_rw [heq]
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ,
      normalizedHaarMeasure_fundamentalDomain rad[fam,Q], ENNReal.toReal_one, one_smul]
  simp_rw [hInner] at hSplit
  have hLeft : fam.constantTerm I f g = ∫ n in DI, fI n ∂μI := by
    change (∫ q : LeftCosetSpace Γᵢ, fI q.out ∂qI) = _
    have hh := hIqI
    rw [show qI = _ from normalizedRationalQuotientHaarMeasure_eq_quotientMeasure rad[fam,I]] at hh ⊢
    rw [LeftCosetSpace.integral_quotientMeasure _ _ _ _ hh.aestronglyMeasurable]
    simp only [representative_eval Γᵢ fI hInvI]
    rfl
  rw [hLeft, hSplit]
  let q := LeftCosetSpace.measurableEquivOfMulEquiv e Γᵤ ΓW hLat
  have hq := LeftCosetSpace.measurePreserving_discreteQuotientMeasure e Γᵤ ΓW hLat dᵤ dW μU μW hp
  have hWInv (r : ΓW) (m : W) : fW (r.val * m) = fW m := by
    let r' : Γᵢ := ⟨l r.val, c.section_principal r.val r.property⟩
    have hr : r'.val.val = r.val.val := c.section_coe r.val
    change f (r.val.val * m.val * g) = f (m.val * g)
    rw [← hr, mul_assoc, hfInv]
  have hCW : Continuous fW := hfc.comp (continuous_subtype_val.mul_const g)
  have hRight := LeftCosetSpace.integral_quotientMeasure ΓW μW DW
    (fun q : LeftCosetSpace ΓW => fW q.out)
    (continuous_representative_eval ΓW fW hWInv hCW).aestronglyMeasurable
  simp only [representative_eval ΓW fW hWInv] at hRight
  rw [← hRight]
  change (∫ qW : LeftCosetSpace ΓW, fW qW.out
    ∂LeftCosetSpace.discreteQuotientMeasure ΓW dW μW) = _
  have hmp : MeasurePreserving q du (LeftCosetSpace.discreteQuotientMeasure ΓW dW μW) := by
    rw [normalizedRationalQuotientHaarMeasure_eq_quotientMeasure]
    exact hq
  rw [← hmp.integral_comp q.measurableEmbedding (fun qW => fW qW.out)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  have hv : q v = LeftCosetSpace.mk ΓW (e (v.out : U)) := by
    conv_lhs => rw [← Quotient.out_eq v]
    rfl
  change fW (q v).out = _
  rw [hv, representative_eval ΓW fW hWInv]
  change f ((e (v.out : U)).val * g) = _
  rw [he]

/-- For a continuous outer-radical invariant input with rational inner-radical invariance,
the ordinary constant term commutes with the normalized translated outer Levi restriction. -/
def NormalizedLeviConstantTermStatement (K : Subgroup A) : Prop :=
  ∀ f : A → ℂ, Continuous f →
    (∀ (r : Γᵢ) (g : A), f (r.val.val * g) = f g) →
    (∀ (n : Nₒ) (g : A), f (n.val * g) = f g) →
    ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K),
      (low).constantTerm L (fam.normalizedRelativeLeviSlice (Q := Q) x k f) =
        fam.normalizedRelativeLeviSlice (Q := Q) x k (fam.constantTerm I f)

set_option maxHeartbeats 2600000 in
theorem normalizedLeviConstantTerm (K : Subgroup A) : fam.NormalizedLeviConstantTermStatement hIQ K := by
  intro f hfc hfInv hfOuter x k
  funext m
  let t := (fam.relativeSplitCoordinatesEquiv Q).symm x
  let xP := fam.relativeParabolicSplitPoint Q t
  let l := map F M (fam.P Q) (fam.l Q)
  let z := fam.relativeSplitAdelicPoint Q x * map F M G j m * k.val
  let a := (fam.halfModulus Q (xP * l m))⁻¹
  have hN (n : U) : n.val ∈ normOneSubgroup F M :=
    range_le_normOne_of_charactersTrivialAlong F ((low).U L) M ((low).iU L ≫ (low).p L)
      (charactersTrivialAlong_of_isUnipotent F _ _ _ ((low).isUnipotentRadical L).1.isUnipotent)
      n.property
  have heval (n : U) :
      fam.normalizedRelativeLeviSlice x k f (n.val * m) = a * f (map F M G j n.val * z) := by
    have hc : Commute (fam.relativeSplitAdelicPoint Q x) (map F M G j n.val) := by
      unfold relativeSplitAdelicPoint
      exact (positivePointMap_commute F M (fam.A Q) (fam.a Q)
        (fam.isCompatible Q).splitComponent.1.2 t.val n.val).map (map F M G j)
    change (fam.halfModulus Q (xP * l (n.val * m)))⁻¹ *
      f (fam.relativeSplitAdelicPoint Q x * map F M G j (n.val * m) * k.val) = _
    have hpow : fam.halfModulus Q (xP * l (n.val * m)) = fam.halfModulus Q (xP * l m) := by
      unfold halfModulus
      rw [InducedInnerProductIntegrable.parameterPower_mul,
        InducedInnerProductIntegrable.parameterPower_mul]
      exact congrArg (_ * ·) (InducedInnerProductIntegrable.parameterPower_map_mul_left _
        (fam.l Q) (hN n) m)
    rw [hpow, map_mul, ← mul_assoc, hc.eq]
    simp only [a, z, mul_assoc]
  change (∫ q : LeftCosetSpace Γᵤ,
      fam.normalizedRelativeLeviSlice x k f ((q.out : U).val * m) ∂du) =
        a * fam.constantTerm I f z
  simp_rw [heval]
  rw [integral_const_mul, fam.intrinsicRadicalConstantTerm hIQ f hfc hfInv hfOuter z]

end Langlands.Global.StandardParabolicFamily
