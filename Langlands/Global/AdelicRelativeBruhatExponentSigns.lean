import Langlands.Global.AdelicTruncatedEisensteinPairing
import Langlands.Global.AdelicRelativeEisensteinIdentityCell
import Langlands.Global.AdelicBruhatLabelRealPartProof
import Langlands.Global.AdelicIntertwiningAdjunctionReduction
import Langlands.Global.AdelicNestedExponentPairingProof
import Langlands.Global.AdelicBruhatSlopeContractionProof
import Langlands.Geometry.Building.RootDatumValuation

/-! # Signs and varying slopes on the relative chamber edges -/

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped Classical CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces
  Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i)

local notation "fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Idx" => StandardIndex F G i ν
local notation "Param" L => ComplexCharacterParameter F ((fam).P L)
local notation "RealParam" L => RealCharacterParameter F ((fam).P L)

/-- The normalized offset is nonpositive on each relative fundamental coweight.
A zero real part implies variation along an imaginary parameter with zero
ambient central component. -/
def HasRelativeAffineEdgeSigns (Q : Set (characterLattice T)) (I R : Idx)
    (a : (fam).AffineExponentLabels I R) : Prop :=
  ∀ (j : Fin a.size) (α : characterLattice T), α ∈ Q → α ∉ R.val →
    ∀ H : V T, (∀ β ∈ R.val, eval T β H = 0) →
      ArthurRelative.levelProjection hG hi ν D Q H = 0 →
      (∀ β ∈ Q, β ∉ R.val → eval T β H = if β = α then 1 else 0) →
      letI := (fam).affineP R
      letI := (fam).finiteTypeP R
      let b := AdelicGroupPoints.complexParameterPairingAt ((fam).P R) (toCharacterDual F i ν R.val H)
      let x := (b (a.offset j - halfModulusParameter F ((fam).P R))).re
      x ≤ 0 ∧ (x = 0 → ∃ t : RealCharacterParameter F ((fam).P I),
        restrictToTorus F i ν I.val t ∈ relativeRootSpanReal i ∧
        b (a.linear j (imaginaryParameter F ((fam).P I) t)) ≠ 0)

omit [NumberField F] in
private theorem pair_eq_of_splitRestriction (sfam : StandardParabolicFamily F G)
    (L : StandardIndex F G sfam.i sfam.ν) (Y Z : Vstar sfam.T)
    (he : rationalCharacterRestrictReal (CommGroupScheme.groupHom (sfam.f L)) Y =
      rationalCharacterRestrictReal (CommGroupScheme.groupHom (sfam.f L)) Z)
    (H : V sfam.T) (hH : ∀ β ∈ L.val, eval sfam.T β H = 0) : pair sfam.T Y H = pair sfam.T Z H := by
  have hy : Y - Z ∈ Submodule.span ℝ ((fun α : characterLattice sfam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' L.val) := by
    rw [← sfam.ker_restrictReal_splitComponent L, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact he
  have hh : Submodule.span ℝ ((fun α : characterLattice sfam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' L.val) ≤
      ((pair sfam.T).flip H).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨β, hβ, rfl⟩
    change (1 : ℝ) ⊗ₜ[ℤ] β ∈ ((pair sfam.T).flip H).ker
    refine LinearMap.mem_ker.mpr ?_
    rw [LinearMap.flip_apply, ← eval_eq_pair]
    exact hH β hβ
  exact sub_eq_zero.mp (by simpa only [LinearMap.mem_ker, LinearMap.flip_apply, map_sub] using hh hy)

omit [NumberField F] [Mono i.hom.hom.left] in
private theorem restrictToTorus_eq_chamberEmbedding {L : Idx} (x : RealParam L) :
    restrictToTorus F i ν L.val x = (fam).chamberEmbedding L x := by
  have := (fam).mono_p L
  have ht : torusToParabolic F i ν L.val = (fam).torus L ≫ (fam).l L := by
    apply (cancel_mono ((fam).p L)).mp
    exact (torusToParabolic_comp F i ν L.val).trans (by
      rw [Category.assoc]
      exact ((fam).torus_comp L).symm)
  exact (congrArg (fun f => rationalCharacterRestrictReal f x) ht).trans
    ((rationalCharacterRestrictReal_apply_eq_pullback _ x).trans
      ((fam).chamberEmbedding_eq_pullback L x).symm)

omit [NumberField F] [Mono i.hom.hom.left] in
private theorem re_pairingAt_eq_pair (R : Idx) (H : V T) (lam : Param R) :
    (AdelicGroupPoints.complexParameterPairingAt ((fam).P R) (toCharacterDual F i ν R.val H) lam).re =
      pair T ((fam).chamberEmbedding R (parameterRealPart F ((fam).P R) lam)) H := by
  rw [complexParameterPairingAt_apply, complexParameterPairing_re]
  exact (realParameterPairing_toCharacterDual F i ν R.val (parameterRealPart F ((fam).P R) lam) H).trans
    (congrArg (fun m => pair T m H) (restrictToTorus_eq_chamberEmbedding hG hi hν _))

omit [NumberField F] in
private theorem eval_eq_eval_of_mem_closure {S : Set (characterLattice T)} {H H' : V T}
    (h : ∀ β ∈ S, eval T β H = eval T β H') {χ : characterLattice T}
    (hχ : χ ∈ AddSubgroup.closure S) : eval T χ H = eval T χ H' := by
  induction hχ using AddSubgroup.closure_induction with
  | mem β hβ => exact h β hβ
  | zero => simp only [Langlands.Geometry.Building.eval_zero_char]
  | add x y _ _ hx hy => simp only [Langlands.Geometry.Building.eval_add_char, hx, hy]
  | neg x _ hx => simp only [Langlands.Geometry.Building.eval_neg_char, hx]

omit [NumberField F] in
private theorem eval_eq_zero_of_two_rootLattices (𝓕 : StandardParabolicFamily F G)
    (Q : StandardIndex F G 𝓕.i 𝓕.ν) (α : SimpleRoot 𝓕.i 𝓕.ν)
    (H : V 𝓕.T) (hH : ∀ β ∈ Q.val, eval 𝓕.T β H = if β = α.val then 1 else 0)
    {χ : characterLattice 𝓕.T} (hχ : χ ∈ AddSubgroup.closure Q.val)
    (hχ' : χ ∈ AddSubgroup.closure (simpleRelativeRoots 𝓕.i 𝓕.ν \ {α.val})) :
    eval 𝓕.T χ H = 0 := by
  obtain ⟨ζ, hp, hz⟩ := 𝓕.exists_simpleRoot_cocharacter α
  let H' := ((latticePairing 𝓕.T α.val ζ : ℝ)⁻¹) ⊗ₜ[ℤ] ζ
  have hne : (latticePairing 𝓕.T α.val ζ : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he (β : characterLattice 𝓕.T) (hβ : β ∈ simpleRelativeRoots 𝓕.i 𝓕.ν) :
      eval 𝓕.T β H' = if β = α.val then 1 else 0 := by
    by_cases h : β = α.val
    · simp [H', h, hne]
    · have hp₀ : latticePairing 𝓕.T β ζ = 0 := hz β hβ h
      change eval 𝓕.T β (((latticePairing 𝓕.T α.val ζ : ℝ)⁻¹) ⊗ₜ[ℤ] ζ) = _
      rw [eval_tmul, hp₀, Int.cast_zero, mul_zero, ite_eq_right h]
  rw [eval_eq_eval_of_mem_closure (fun β hβ => (hH β hβ).trans (he β (Q.property hβ)).symm) hχ,
    eval_eq_eval_of_mem_closure (H' := 0) (fun β hβ => by
      rw [he β hβ.1, ite_eq_right (by simpa only [Set.mem_singleton_iff] using hβ.2), map_zero]) hχ',
    map_zero]

/-- The edge-sign property of a finite list of affine exponent labels for an arbitrary standard
parabolic family, stated with real exponents in `𝔞_0^*`. At a relative chamber edge `α` the
normalized offset pairs nonpositively with every zero-central-component edge cocharacter `H`;
when the pairing vanishes, the slope pairing with `H` is the pairing with a nonzero coroot
vector `H'` annihilating the inducing simple roots. -/
def StandardParabolicFamily.HasAffineEdgeSigns (𝓕 : StandardParabolicFamily F G)
    (E : RelativeRootReflectionData 𝓕.i) (Q : Set (characterLattice 𝓕.T))
    (I R : StandardIndex F G 𝓕.i 𝓕.ν) (a : 𝓕.AffineExponentLabels I R) : Prop :=
  ∀ (j : Fin a.size) (α : characterLattice 𝓕.T), α ∈ Q → α ∉ R.val →
    ∀ H : V 𝓕.T, (∀ β ∈ R.val, eval 𝓕.T β H = 0) → H ∈ E.realCorootSpan →
      (∀ β ∈ Q, β ∉ R.val → eval 𝓕.T β H = if β = α then 1 else 0) →
      pair 𝓕.T (𝓕.realExponent R (a.offset j - halfModulusParameter F (𝓕.P R))) H ≤ 0 ∧
      (pair 𝓕.T (𝓕.realExponent R (a.offset j - halfModulusParameter F (𝓕.P R))) H = 0 →
        ∃ H' : V 𝓕.T, H' ≠ 0 ∧ H' ∈ rootAnnihilator 𝓕.T I.val ∧ H' ∈ E.realCorootSpan ∧
          ∀ t : RealCharacterParameter F (𝓕.P I),
            pair 𝓕.T (𝓕.realExponent R (a.linear j (realToComplexParameter (𝓕.P I) t))) H =
              pair 𝓕.T (𝓕.chamberEmbedding I t) H')

section Generic

variable {𝓕 : StandardParabolicFamily F G} (E : RelativeRootReflectionData 𝓕.i)
  {I Q R : StandardIndex F G 𝓕.i 𝓕.ν} (bQ : 𝓕.StandardBruhatConstantTermData I Q)
  (b : 𝓕.StandardBruhatConstantTermData I R) (w : b.Index)

local notation "S" => b.sourceIndex w
local notation "J" => b.targetIndex w
local notation "π" => b.targetLeviRetraction w
local notation "slope" => (b.piece w).exponentSlope (b.targetIndex_le w) π
local notation "offset" => (b.piece w).exponentOffset (b.targetIndex_le w) π

set_option maxHeartbeats 1600000 in
/-- The nonpositive coefficient at a relative chamber edge is the pairing of the real part of
its normalized Bruhat offset with the edge cocharacter. If it vanishes, the slope pairing is
the pairing with a nonzero coroot vector annihilating the inducing simple roots. -/
theorem relativeBruhatExponentSigns (hIQ : I ≤ Q)
    (hw : w.val ∈ doubleCoset bQ.system (𝓕.simpleRootsOfIndex Q) (𝓕.simpleRootsOfIndex I) 1)
    [Fintype (𝓕.OmittedLeviSimpleRoot 𝓕.top J)]
    (mu : ComplexCharacterParameter F (𝓕.P S)) (y : 𝓕.OmittedLeviSimpleRoot 𝓕.top J → ℝ)
    (hy : ∀ δ, y δ ≤ 0)
    (hyres : rationalCharacterRestrictReal (CommGroupScheme.groupHom (𝓕.f J))
      (𝓕.chamberEmbedding J (parameterRealPart F (𝓕.P J)
        (weylParameter (𝓕.l S) (b.piece w).conjugation π mu))) =
        rationalCharacterRestrictReal (CommGroupScheme.groupHom (𝓕.f J))
          (∑ δ, y δ ⊗ₜ[ℤ] δ.val.val))
    (hyzero : ∀ δ, y δ = 0 ↔ ∀ β ∈ I.val, schemeWeylCharacterAction 𝓕.i w.val β ∈
      AddSubgroup.closure (simpleRelativeRoots 𝓕.i 𝓕.ν \ {δ.val.val}))
    (α : characterLattice 𝓕.T) (hα : α ∈ Q.val) (hnα : α ∉ R.val)
    (H : V 𝓕.T) (hR : ∀ β ∈ R.val, eval 𝓕.T β H = 0) (hcoroot : H ∈ E.realCorootSpan)
    (hEdge : ∀ β ∈ Q.val, β ∉ R.val → eval 𝓕.T β H = if β = α then 1 else 0) :
    pair 𝓕.T (𝓕.realExponent R (offset (mu + halfModulusParameter F (𝓕.P S)) -
      halfModulusParameter F (𝓕.P R))) H ≤ 0 ∧
    (pair 𝓕.T (𝓕.realExponent R (offset (mu + halfModulusParameter F (𝓕.P S)) -
      halfModulusParameter F (𝓕.P R))) H = 0 →
      ∃ H' : V 𝓕.T, H' ≠ 0 ∧ H' ∈ rootAnnihilator 𝓕.T I.val ∧ H' ∈ E.realCorootSpan ∧
        ∀ t : RealCharacterParameter F (𝓕.P I),
          pair 𝓕.T (𝓕.realExponent R (slope (realToComplexParameter (𝓕.P I) t))) H =
            pair 𝓕.T (𝓕.chamberEmbedding I t) H') := by
  have : Mono 𝓕.i.hom.hom.left := 𝓕.maximalSplit.isSplitSubtorus.mono
  let : Fintype (relativeWeylGroup 𝓕.i) :=
    @Fintype.ofFinite _ (𝓕.connectedReductive.finite_relativeWeylGroup 𝓕.i 𝓕.maximalSplit)
  let δ : 𝓕.OmittedLeviSimpleRoot 𝓕.top J :=
    ⟨⟨α, Q.property hα⟩, Q.property hα, fun h => hnα (b.targetIndex_le w h)⟩
  have hY (β : 𝓕.OmittedLeviSimpleRoot 𝓕.top J) (hb : β.val.val ∉ Q.val) : y β = 0 := by
    apply (hyzero β).mpr
    intro root hroot
    have hQ' : Q.val ⊆ simpleRelativeRoots 𝓕.i 𝓕.ν \ {β.val.val} := by
      intro x hx
      refine ⟨Q.property hx, ?_⟩
      rw [Set.mem_singleton_iff]
      exact fun (he : x = β.val.val) => hb (he ▸ hx)
    exact AddSubgroup.closure_mono hQ' (bQ.weyl_mem_outerRootLattice_of_mem_identityFibre hIQ hw hroot)
  have heval (β : characterLattice 𝓕.T) (hb : β ∈ Q.val) :
      eval 𝓕.T β H = if β = α then 1 else 0 := by
    by_cases h : β ∈ R.val
    · rw [hR β h, ite_eq_right (fun e : β = α => hnα (e ▸ h))]
    · exact hEdge β hb h
  have hsum : pair 𝓕.T (∑ β : 𝓕.OmittedLeviSimpleRoot 𝓕.top J, y β ⊗ₜ[ℤ] β.val.val) H = y δ := by
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single δ]
    · rw [show y δ ⊗ₜ[ℤ] δ.val.val = y δ • ((1 : ℝ) ⊗ₜ[ℤ] α) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul,
        LinearMap.smul_apply, smul_eq_mul, ← eval_eq_pair, heval α hα, ite_eq_left rfl, mul_one]
    · intro β _ hβ
      by_cases hb : β.val.val ∈ Q.val
      · have hbα : β.val.val ≠ α := fun e => hβ (Subtype.ext (Subtype.ext e))
        rw [show y β ⊗ₜ[ℤ] β.val.val = y β • ((1 : ℝ) ⊗ₜ[ℤ] β.val.val) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul,
          LinearMap.smul_apply, smul_eq_mul, ← eval_eq_pair, heval _ hb, ite_eq_right hbα, mul_zero]
      · rw [hY β hb, zero_tmul, map_zero, LinearMap.zero_apply]
    · simp
  have hRann : H ∈ rootAnnihilator 𝓕.T R.val := (mem_rootAnnihilator _ _).mpr hR
  have hx : pair 𝓕.T (𝓕.realExponent R (offset (mu + halfModulusParameter F (𝓕.P S)) -
      halfModulusParameter F (𝓕.P R))) H = y δ := by
    rw [StandardParabolicFamily.StandardBruhatPiece.exponentOffset, add_sub_cancel_right,
      add_sub_cancel_right, BruhatSlopeContraction.pair_nestedExponentRestrict _ _ hRann]
    exact (pair_eq_of_splitRestriction 𝓕 J _ _ hyres H
      (fun β hb => hR β (b.targetIndex_le w hb))).trans hsum
  rw [hx]
  refine ⟨hy δ, fun hz => ?_⟩
  let H' := relativeWeylRealAction 𝓕.i w.val⁻¹ H
  have hback : relativeWeylRealAction 𝓕.i w.val H' = H := by
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hroot : H' ∈ rootAnnihilator 𝓕.T I.val := by
    apply (mem_rootAnnihilator _ _).mpr
    intro β hβ
    have he := eval_eq_zero_of_two_rootLattices 𝓕 Q ⟨α, Q.property hα⟩ H heval
      (bQ.weyl_mem_outerRootLattice_of_mem_identityFibre hIQ hw hβ) ((hyzero δ).mp hz β hβ)
    have hp := RealTorusSpace.pair_relativeWeyl 𝓕.i w.val ((1 : ℝ) ⊗ₜ[ℤ] β) H'
    rw [hback, relativeWeylRealCharacterAction_tmul, ← eval_eq_pair, ← eval_eq_pair] at hp
    exact hp.symm.trans he
  have hcoroot' : H' ∈ E.realCorootSpan := by
    have hCompl := ArthurRelative.isCompl_relativeRootSpanReal 𝓕.connectedReductive 𝓕.maximalSplit
    rw [E.realCorootSpan_eq_annihilator 𝓕.maximalSplit.isSplitSubtorus.1 hCompl 𝓕.torusForm
      𝓕.isWeylInvariantInnerProduct_torusForm] at hcoroot ⊢
    rw [RealTorusSpace.mem_cocharacterAnnihilator] at hcoroot ⊢
    rintro _ ⟨χ, rfl⟩
    have hp := GroupScheme.pair_relativeWeyl 𝓕.i w.val (rationalCharacterRestrictReal 𝓕.i χ) H'
    rw [hback, relativeWeylFullRealAction_restrictionRange] at hp
    exact hp.symm.trans (hcoroot _ ⟨χ, rfl⟩)
  have hn : H' ≠ 0 := by
    intro h
    have hzero : H = 0 := by rw [← hback, h]; exact (relativeWeylRealAction 𝓕.i w.val).map_zero
    have hh := heval α hα
    simp [hzero] at hh
  refine ⟨H', hn, hroot, hcoroot', fun t => ?_⟩
  let lam := realToComplexParameter (𝓕.P I) t
  change pair 𝓕.T (𝓕.realExponent R
    (𝓕.nestedExponentRestrict (b.targetIndex_le w) (b.transportedParameter w lam))) H = _
  rw [BruhatSlopeContraction.pair_nestedExponentRestrict _ _ hRann]
  have he := 𝓕.standardBruhatParameter I S J (b.piece w).source.inclusion (b.lift w)
    (b.piece w).conjugation π (b.piece w).source.inclusion_comp (b.targetLeviRetraction_comp w)
    (b.piece w).weylLevi lam
  rw [b.lift_spec w] at he
  change 𝓕.chamberEmbedding J (parameterRealPart F (𝓕.P J) (b.transportedParameter w lam)) = _ at he
  have hre : parameterRealPart F (𝓕.P I) lam = t := by
    simpa only [one_smul, Complex.one_re] using
      (parameterRealPart_smul_realToComplexParameter (1 : ℂ) t)
  change pair 𝓕.T (𝓕.chamberEmbedding J (parameterRealPart F (𝓕.P J)
    (b.transportedParameter w lam))) H = _
  rw [he, ← hback, RealTorusSpace.pair_relativeWeyl, hre]

end Generic

private local instance : Fintype (relativeWeylGroup (fam).i) :=
  @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)

omit [NumberField F] in
private theorem exists_rootParameter_pair_ne_zero (I : Idx) (H : V T)
    (hHroot : H ∈ rootAnnihilator T I.val) (hHcoroot : H ∈ D.realCorootSpan) (hH : H ≠ 0) :
    ∃ t : RealParam I, restrictToTorus F i ν I.val t ∈ relativeRootSpanReal i ∧
      pair T (restrictToTorus F i ν I.val t) H ≠ 0 := by
  by_contra! h
  have hann := D.realCorootSpan_le_annihilator (fam).torusForm
    (fam).isWeylInvariantInnerProduct_torusForm hHcoroot
  have hall (t : RealParam I) : pair T (restrictToTorus F i ν I.val t) H = 0 := by
    let z := restrictToTorus F i ν I.val t
    obtain ⟨χ, hχ⟩ := ArthurRelative.sub_toRootSpan_mem hG hi z
    let c : RealParam I := rationalCharacterRestrictReal ((fam).p I) χ
    have hc : restrictToTorus F i ν I.val c = rationalCharacterRestrictReal i χ := by
      change rationalCharacterRestrictReal (torusToParabolic F i ν I.val)
        (rationalCharacterRestrictReal (Standard.parabolicHom i ν I.val) χ) = _
      rw [rationalCharacterRestrictReal_comp_apply, torusToParabolic_comp]
    have he : restrictToTorus F i ν I.val (t - c) = (ArthurRelative.toRootSpan hG hi z : Vstar T) := by
      rw [map_sub, hc, hχ, sub_sub_cancel]
    have h₀ := h (t - c) (by rw [he]; exact (ArthurRelative.toRootSpan hG hi z).property)
    have h₁ := (mem_cocharacterAnnihilator _ _).mp hann _ ⟨χ, rfl⟩
    rw [map_sub, hc, map_sub, LinearMap.sub_apply, h₁, sub_zero] at h₀
    exact h₀
  let M := (toCharacterDual F i ν I.val).domRestrict (rootAnnihilator T I.val)
  have hM : Function.Injective M :=
    (parabolicSpacesComparison F G hG T i hi ν hν D I.val I.property).2.2.2.2.1
  have hz : M ⟨H, hHroot⟩ = M 0 := by
    rw [map_zero]
    refine AddMonoidHom.ext fun χ => ?_
    exact hall ((1 : ℝ) ⊗ₜ[ℤ] χ)
  exact hH (congrArg Subtype.val (hM hz))

omit [NumberField F] in
/-- The generic edge-sign property for the represented standard parabolics gives the edge-sign
property stated with the pairings `⟨λ, H⟩` of complex parameters. -/
theorem hasRelativeAffineEdgeSigns_of_hasAffineEdgeSigns (Q : Set (characterLattice T)) (I R : Idx)
    (a : (fam).AffineExponentLabels I R) (h : (fam).HasAffineEdgeSigns D Q I R a) :
    HasRelativeAffineEdgeSigns hG hi hν D Q I R a := by
  intro j α hα hnα H hR hQ hEdge
  have hcoroot : H ∈ D.realCorootSpan := by
    have hs := ArthurRelative.sub_levelProjection_mem_span hG hi (ν := ν) D Q H
    rw [hQ, sub_zero] at hs
    have hsubset : D.realCorootsOf Q ⊆ Set.range D.realCoroot := by
      rintro _ ⟨root, _, rfl⟩
      exact ⟨root, rfl⟩
    exact Submodule.span_mono hsubset hs
  obtain ⟨hle, hzero⟩ := h j α hα hnα H hR hcoroot hEdge
  dsimp only
  rw [re_pairingAt_eq_pair hG hi hν]
  refine ⟨hle, fun hz => ?_⟩
  obtain ⟨H', hn, hroot, hcoroot', hslope⟩ := hzero hz
  obtain ⟨t, ht, htne⟩ := exists_rootParameter_pair_ne_zero hG hi hν D I H' hroot hcoroot' hn
  refine ⟨t, ht, fun hL => ?_⟩
  rw [imaginaryParameter_eq_I_smul, map_smul, map_smul, smul_eq_mul] at hL
  have h₀ := (mul_eq_zero.mp hL).resolve_left Complex.I_ne_zero
  have h₁ := congrArg Complex.re h₀
  rw [re_pairingAt_eq_pair hG hi hν, Complex.zero_re] at h₁
  rw [restrictToTorus_eq_chamberEmbedding hG hi hν] at htne
  exact htne ((hslope t).symm.trans h₁)

end Langlands.Global
