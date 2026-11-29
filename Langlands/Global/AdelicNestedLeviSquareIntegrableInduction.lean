import Langlands.Global.AdelicNormalizedLeviSliceAutomorphy
import Langlands.Global.AdelicNormOneLeviSliceIntegrability
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.AdelicSplitComponentShifts

/-! # Square-integrable inducing data on the intrinsic nested parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions InducedInnerProductIntegrable

private theorem memLp_compact_family {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (mu : Measure X) [IsProbabilityMeasure mu] (nu : Measure Y) [SFinite nu]
    (v : X → Y → ℂ) (hcont : ∀ y, Continuous (fun x => v x y))
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)))
    (hLp : ∀ x, MemLp (v x) 2 nu) :
    MemLp (fun z : X × Y => v z.1 z.2) 2 (mu.prod nu) := by
  classical
  let W := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ W := hfin
  let L : Submodule ℂ (Y → ℂ) :=
    { carrier := {f | MemLp f 2 nu}
      zero_mem' := MemLp.zero
      add_mem' := fun hf hg => hf.add hg
      smul_mem' := fun c _ hf => hf.const_smul c }
  have hW : W ≤ L := Submodule.span_le.mpr (Set.range_subset_iff.mpr hLp)
  let w (x : X) : W := ⟨v x, Submodule.subset_span (Set.mem_range_self x)⟩
  let a := Module.finBasis ℂ W
  let ξ (i : Fin (Module.finrank ℂ W)) (x : X) : ℂ := a.equivFun (w x) i
  have hc (i : Fin (Module.finrank ℂ W)) : Continuous (ξ i) :=
    (continuous_apply i).comp ((continuous_equivFun_basis a).comp ((continuous_pi hcont).subtype_mk _))
  have hexp (z : X × Y) : v z.1 z.2 = ∑ i, ξ i z.1 * (a i).val z.2 := by
    have he := congrArg (fun u : W => u.val z.2) (a.sum_repr (w z.1))
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, ξ, Module.Basis.equivFun_apply, w] using he.symm
  simp_rw [hexp]
  apply memLp_finsetSum
  intro i _
  obtain ⟨B, hB⟩ := (isCompact_range (hc i).norm).bddAbove
  have hξ : MemLp (fun z : X × Y => ξ i z.1) ⊤ (mu.prod nu) :=
    memLp_top_of_bound ((hc i).measurable.comp measurable_fst).aestronglyMeasurable B
      (Eventually.of_forall fun z => hB (Set.mem_range_self z.1))
  have ha : MemLp (a i).val 2 nu := hW (a i).property
  exact hξ.fun_mul (ha.comp_measurePreserving measurePreserving_snd)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)
  {K : Subgroup (AdelicGroupPoints F G)} (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))

local notation "M" => fam.M Q
local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "inc" => map F M G j
local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local notation "KM" => K.comap (inc).toMonoidHom
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "A" => AdelicGroupPoints F G
local notation "MI" => fam.M I
local notation "ML" => (low).M L
local notation "jI" => map F MI G (fam.l I ≫ fam.p I)
local notation "jL" => map F ML M ((low).l L ≫ (low).p L)
local notation "QI" => NormOneRationalQuotient F MI
local notation "QL" => NormOneRationalQuotient F ML
local notation "dI" => normOneRationalQuotientHaarMeasure F MI
local notation "dL" => normOneRationalQuotientHaarMeasure F ML
local notation "rep[" m "]" => (Quotient.out m).val

variable {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "rhoM" => rho.restrict j
local notation "hsM" => fam.leviSmooth Q
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM
local notation "A2" => IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc (fam.p I) (fam.iU I) (fam.l I)

set_option maxHeartbeats 4300000 in
private theorem memLp_normOneSlice_nested (hMax : IsMaximalCompactSubgroup F G K)
    (hMaxM : IsMaximalCompactSubgroup F M KM) {f : A → ℂ} (hf : A2 f)
    (x : fam.relativeSimpleRoots Q → ℝ) (k : K) (u : KM) :
    MemLp (fun z : QL => fam.normalizedRelativeLeviSlice x k f ((jL) rep[z] * u.val)) 2 dL := by
  let e := fam.intrinsicNestedLeviIso Q I hIQ
  let p := normOneQuotientIso e
  let v := normOnePointsIso e
  let k' : K := (⟨inc u.val, u.property⟩ : K) * k
  let s₀ (m : normOneSubgroup F MI) := f (jI m.val * k'.val)
  let a (z : QI) := s₀ z.out
  let b := fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm x)
  let c := fam.splitLift hIQ ⟨b, fam.relativeParabolicSplitPoint_mem Q _⟩
  let scale := (fam.halfModulus Q b)⁻¹ * fam.halfModulus I c.val
  have hAut : fam.IsAutomorphicOn hsmooth Kinf rho I f := hf.1
  have hInt := (fam.isSquareIntegrableInducedForm_iff_normOneLeviSquare I hKc rho hsmooth hcalc
    hf.1 hf.2.1).mp hf
  have hInt' : Integrable (fun w : K × QI => ‖(fun _ : QI => (1 : ℂ)) w.2 *
      f (jI rep[w.2] * w.1.val)‖ ^ 2) ((compactHaarProbability F G K hKc).prod dI) := by
    simp only [one_mul]
    exact hInt
  have hA : MemLp a 2 dI := by
    simpa only [one_mul] using fam.normOneLeviSliceIntegrability I hKc rho hsmooth hMax f hAut
      (fun _ => 1) aestronglyMeasurable_const hInt' k'
  obtain ⟨s, _, hs⟩ := normOneQuotientIsoHaar e
  have hp : MeasurePreserving p dL ((s : ℝ≥0∞) • dI) := ⟨p.measurable, hs⟩
  have hmem := ((hA.smul_measure ENNReal.coe_ne_top).comp_measurePreserving hp).const_smul scale
  refine MemLp.ae_eq (Eventually.of_forall fun z => ?_) hmem
  have hr (rationalPoint : rationalNormOneSubgroup F MI) (m : normOneSubgroup F MI) :
      s₀ (rationalPoint.val * m) = s₀ m := by
    obtain ⟨r, hr⟩ := rationalPoint.property
    have hm : rationalPoint.val.val ∈ rationalSubgroup F MI := ⟨r, congrArg Subtype.val hr⟩
    simpa only [s₀, Subgroup.coe_mul, map_comp_apply_of_hom] using form_rational_mul hf.1.1 hm m.val k'.val
  have hz : p z = LeftCosetSpace.mk (rationalNormOneSubgroup F MI) (v z.out) := by
    calc
      _ = p (LeftCosetSpace.mk (rationalNormOneSubgroup F ML) z.out) :=
        congrArg p (Quotient.out_eq z).symm
      _ = _ := normOneQuotientIso_mk e _
  have hv : a (p z) = s₀ (v z.out) := by
    dsimp only [a]
    rw [hz, LeftCosetSpace.out_mk_of_invariant _ s₀ (fun r h => hr ⟨r, h⟩)]
  have hm : jL rep[z] * u.val ∈ normOneSubgroup F M :=
    (normOneSubgroup F M).mul_mem
      (mapNormOne F ML M ((low).l L ≫ (low).p L) z.out).property
      (compactToNormOne KM hMaxM.1 u).property
  have hj : inc (jL rep[z]) = jI (v z.out).val := by
    change inc (jL rep[z]) = jI (map F ML MI e.hom rep[z])
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, fam.intrinsicNestedLeviIso_hom_comp Q I hIQ]
  have hc : fam.relativeSplitAdelicPoint Q x = map F (fam.P I) G (fam.p I) c.val := by
    rw [fam.map_splitLift hIQ]
    exact (fam.map_relativeParabolicSplitPoint Q _).symm
  change scale * a (p z) = fam.normalizedRelativeLeviSlice x k f (jL rep[z] * u.val)
  rw [hv]
  unfold normalizedRelativeLeviSlice
  change scale * s₀ (v z.out) =
    (fam.halfModulus Q (b * map F M (fam.P Q) (fam.l Q) (jL rep[z] * u.val)))⁻¹ *
      f (fam.relativeSplitAdelicPoint Q x * inc (jL rep[z] * u.val) * k.val)
  have hb : fam.halfModulus Q (b * map F M (fam.P Q) (fam.l Q) (jL rep[z] * u.val)) =
      fam.halfModulus Q b := by
    unfold halfModulus
    rw [parameterPower_mul, parameterPower_map_of_mem_normOne _ _ hm, mul_one]
  rw [hb, hc, map_mul inc, hj]
  have harg :
      map F (fam.P I) G (fam.p I) c.val * (jI (v z.out).val * inc u.val) * k.val =
        map F (fam.P I) G (fam.p I) c.val * (jI (v z.out).val * k'.val) := by
    simp only [k', Subgroup.coe_mul, mul_assoc]
  rw [harg, fam.splitComponentEquivariant_apply I hf.2.1 c.property]
  exact mul_assoc _ _ _

/-- Every normalized outer Levi slice of square-integrable inner inducing data is
square-integrable inducing data for the intrinsic parabolic, with the inherited compact. -/
def NestedLeviSquareIntegrableInductionStatement : Prop :=
  IsMaximalCompactSubgroup F G K →
  ∀ (hMaxM : IsMaximalCompactSubgroup F M KM), IsIwasawaCompact ((low).p (low).bot) KM →
    IsClosedSubgroup rho →
  ∀ (f : A → ℂ), A2 f → ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K),
    IsSquareIntegrableInducedForm KM hMaxM.1 rhoM hsM hcM ((low).p L) ((low).iU L) ((low).l L)
      (fam.normalizedRelativeLeviSlice x k f)

set_option maxHeartbeats 4500000 in
theorem nestedLeviSquareIntegrableInduction :
    fam.NestedLeviSquareIntegrableInductionStatement hIQ hKc rho hsmooth hcalc := by
  intro hMax hMaxM hKM hρ f hf x k
  let g := fam.normalizedRelativeLeviSlice x k f
  let mu := compactHaarProbability F M KM hMaxM.1
  let : CompactSpace KM := isCompact_iff_compactSpace.mp hMaxM.1
  let : IsProbabilityMeasure mu := compactHaarProbability_isProbabilityMeasure _ _ _ _
  let : IsFiniteMeasure dL :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive
      F ML ((low).isCompatible L).levi.isConnectedReductive
  obtain ⟨hAut, hCov⟩ := fam.normalizedNestedLeviSliceInductionData Q hsmooth rho hIQ
    hKM hMaxM hρ f hf.1 hf.2.1 x k
  apply ((low).isSquareIntegrableInducedForm_iff_normOneLeviSquare L hMaxM.1 rhoM hsM hcM hAut hCov).mpr
  let V := Submodule.span ℂ (Set.range fun u : KM => fun m : AdelicGroupPoints F M => g (m * u.val))
  let : FiniteDimensional ℂ V := finiteDimensional_span_compactTranslates hMaxM hAut.2.1 hAut.2.2.1
  let T := LinearMap.funLeft ℂ ℂ (fun z : QL => jL rep[z])
  let b (u : KM) (z : QL) := g (jL rep[z] * u.val)
  have hFin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) := by
    apply Submodule.finiteDimensional_of_le (S₂ := V.map T)
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact ⟨_, Submodule.subset_span (Set.mem_range_self u), rfl⟩
  have hCont (z : QL) : Continuous fun u : KM => b u z :=
    hAut.2.1.1.comp (continuous_const.mul continuous_subtype_val)
  have hLp : MemLp (fun z : KM × QL => b z.1 z.2) 2 (mu.prod dL) :=
    memLp_compact_family mu dL b hCont hFin
      (fam.memLp_normOneSlice_nested hIQ hKc rho hsmooth hcalc hMax hMaxM hf x k)
  have hInt := (integrable_norm_rpow_iff (p := 2) hLp.aestronglyMeasurable
    (by norm_num) (by norm_num)).mpr hLp
  unfold normOneLeviSquare
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b, g, map_comp_apply_of_hom] using hInt

end Langlands.Global.StandardParabolicFamily
