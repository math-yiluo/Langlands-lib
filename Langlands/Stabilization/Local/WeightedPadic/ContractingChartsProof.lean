import Langlands.Stabilization.Local.WeightedPadic.ContractingCharts
import Langlands.Representation.Exponents.CasselmanConeNormBounds
import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedProof
import Langlands.Representation.Exponents.UnitaryJacquetPartTemperedProof
import Langlands.Representation.Exponents.ScalarTargetWeightRestriction
import Langlands.Representation.Exponents.TemperedLeviJacquetDecomposition
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Plancherel.RationalTwistStabilizer

/-! # Detecting tempered Jacquet constituents by one contracting point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic Plancherel
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

namespace Contraction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

private theorem bound (Q : SourceLevi M N) {A : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : A.toGrp ⟶ N.G} (ha : IsSplitComponent a)
    (c : cocharacterLattice A) (hc : SubgroupFunctor.range (Q.L.radical ≫ Q.L.incl) =
      Dynamic.unipotent (CommGroupScheme.groupHom c ≫ a ≫ Q.L.levi ≫ Q.L.incl))
    (x : Fˣ) (hx : (fieldOrderUnits F x).toAdd = 1)
    (χ : rationalPoints A.toGrp →* ℂˣ)
    (hχ : letI := RationalPointFamily.splitComponentPointTopology ha
      IsOpen (χ.ker : Set (rationalPoints A.toGrp)))
    (pres : ParabolicRootPresentation Q.L.incl Q.L.levi a)
    (hcone : SplitTorus.normalizedRealPart ha.isCentralSplitTorus.1.1 χ ∈ pres.nonnegCone) :
    let t := CocharacterUniformizer.cocharacterPoints F A c x
    ‖(χ t : ℂ)‖ < 1 ∨ ‖(χ t : ℂ)‖ = 1 ∧
      SplitTorus.normalizedRealPart ha.isCentralSplitTorus.1.1 χ = 0 := by
  have := M.D.reductive.smooth
  have := ha.isAffine
  let hA := ha.isCentralSplitTorus.1.1
  let y := SplitTorus.normalizedRealPart hA χ
  let t := CocharacterUniformizer.cocharacterPoints F A c x
  let e := ParabolicRootPresentation.cocharacterEvaluation c
  have he : 0 ≤ e y :=
    RootCombination.linearMap_nonneg_of_mem_nonneg pres.finite_restrictedRoots e
      (fun _ hβ => (pres.cocharacterEvaluation_pos_of_mem_restrictedRoots
        Q.L.unipotent c hc hβ).le) hcone
  have hnorm : ‖(χ t : ℂ)‖ = (LocalField.residueCardinality F : ℝ) ^ (-(e y)) := by
    rw [SplitTorus.norm_eq_rpow_normalizedRealPart hA χ hχ t,
      SplitTorus.valuation_cocharacterPoints_of_order_one hA x hx c]
    rfl
  rcases he.eq_or_lt with h | h
  · refine Or.inr ⟨?_, (pres.cocharacterEvaluation_eq_zero_iff_of_mem_nonnegCone
      Q.L.unipotent c hc hcone).mp h.symm⟩
    rw [hnorm, ← h, neg_zero, Real.rpow_zero]
  · exact Or.inl (hnorm.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast LocalField.residueCardinality_gt_one F) (neg_neg_of_pos h)))

section Weight

variable [NonarchimedeanGroup (rationalPoints N.G)]

private theorem select (C B : SmoothRep.{0,0,u} ℂ (rationalPoints N.G))
    (hC : C.IsAdmissible) (hB : B.IsAdmissible) (hi : B.IsIrreducible)
    (q : C.representation.IntertwiningMap B.representation) (hq : Function.Surjective q)
    {A : Type} [Group A] (j : A →* rationalPoints N.G)
    (hj : ∀ t, j t ∈ Subgroup.center (rationalPoints N.G)) :
    ∃ χ : A →* ℂˣ, (∀ t v, B.representation (j t) v = (χ t : ℂ) • v) ∧
      ∃ w : C, w ∈ generalizedWeightSpace C.representation j χ hj ∧ q w ≠ 0 := by
  let : B.representation.IsIrreducible := hi
  have : Nontrivial B := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints N.G))
    B.representation.asModule
  obtain ⟨ω, ⟨_, hω⟩, _⟩ := admissibleSchur_centralCharacter B.representation hB hi
  let χ := ω.comp (j.codRestrict _ hj)
  have hχ : ∀ t v, B.representation (j t) v = (χ t : ℂ) • v := fun t => hω ⟨j t, hj t⟩
  refine ⟨χ, hχ, ?_⟩
  by_contra! h
  have hspan := generalizedWeightSpace_iSup_eq_top C.representation j hj C.isSmooth
    (CentralDecomposition.admissible_centerFinite C.representation hC)
  have hle : ⊤ ≤ q.toLinearMap.ker := by
    rw [← hspan]
    refine iSup_le fun ψ v hv => ?_
    by_cases he : ψ = χ
    · subst ψ
      exact h v hv
    · have hm := map_mem_generalizedWeightSpace j ψ hj q hv
      rw [generalizedWeightSpace_eq_bot_of_scalar_ne B.representation j hj χ ψ hχ he] at hm
      exact hm
  obtain ⟨y, hy⟩ := exists_ne (0 : B)
  obtain ⟨v, rfl⟩ := hq y
  exact hy (hle (show v ∈ (⊤ : Submodule ℂ C) from trivial))

end Weight

local notation "N₀" => rationalPoints N.G

set_option maxHeartbeats 1800000 in
private theorem factor [CharZero F] [NonarchimedeanGroup N₀]
    (Q : SourceLevi M N) (z : Subgroup.center N₀) (hz : ContractingPoint Q z)
    (τ : TemperedOmega.{u} M) (B : SmoothRep.{0,0,u} ℂ N₀) (hB : B.IsAdmissible)
    (hi : B.IsIrreducible) (hq : SmoothRep.IsSubquotient B (ordinaryJacquet Q τ)) :
    ∃ d : ℂˣ, (∀ v, B.representation z.val v = (d : ℂ) • v) ∧
      (‖(d : ℂ)‖ < 1 ∨ ‖(d : ℂ)‖ = 1 ∧ IsNormalizedExponentTempered N.D.reductive B) := by
  obtain ⟨A, a, c, x, ha, hc, hx, hz⟩ := hz
  let : NonarchimedeanGroup (rationalPoints M.G) := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  obtain ⟨b, _⟩ := τ.unitary
  have ht : IsNormalizedExponentTempered M.D.reductive τ.π :=
    (normalizedExponentAnalyticTempered F M.G M.D.reductive τ.π τ.admissible τ.length ⟨b⟩).mpr τ.tempered
  have hJ : (ordinaryJacquet Q τ).IsAdmissible := ht.isAdmissible_leviJacquetFunctor_obj
    Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic Q.L.rational Q.L.unipotent Q.L.decomposition ha
  obtain ⟨C, i, q, hiC, hqC⟩ := SmoothRep.isSubquotient_iff_exists.mp hq
  let j := rationalPoints.map a
  have hj : ∀ t, j t ∈ Subgroup.center N₀ := ha.isCentralSplitTorus.isCentral.map_mem_center
  have hC : C.IsAdmissible := isAdmissible_of_injective (SmoothRep.hom i) hiC hJ
  obtain ⟨χ, hχ, w, hw, hn⟩ := select (N := N) C B hC hB hi (SmoothRep.hom q) hqC j hj
  let t := CocharacterUniformizer.cocharacterPoints F A c x
  refine ⟨χ t, by rw [hz]; exact hχ t, ?_⟩
  let W := generalizedWeightSpace C.representation j χ hj
  let J := (jacquetFunctor Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic Q.L.unipotent
    Q.L.rational Q.L.decomposition).obj τ.π
  have := (isClosed_leviPoints Q.L.incl Q.L.levi Q.L.parabolic Q.L.rational).locallyCompactSpace
  have hmap (v : C) (hv : v ∈ W) : SmoothRep.hom i v ∈ normalizedJacquetWeightSpace
      Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic Q.L.rational Q.L.unipotent
      Q.L.decomposition ha τ.π χ := by
    exact map_mem_generalizedWeightSpace_of_comp C.representation j hj J.representation
      (splitComponentPointsMap (Q.L.levi ≫ Q.L.incl) a)
      (splitComponentPointsMap_mem_center (Q.L.levi ≫ Q.L.incl) ha) C.isSmooth J.isSmooth
      (SmoothRep.hom i).toLinearMap (fun y => ((SmoothRep.hom i).isIntertwining' (j y)).symm) χ hv
  have he : IsNormalizedJacquetExponent Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic
      Q.L.rational Q.L.unipotent Q.L.decomposition ha τ.π χ := by
    apply (isNormalizedJacquetExponent_iff _ _ _ _ _ _ _ ha τ.π χ).mpr
    apply (normalizedJacquetWeightSpace_ne_bot_iff _ _ _ _ _ _ _ ha τ.π χ).mp
    intro hbot
    have h := hmap w hw
    rw [hbot] at h
    have h0 : w = 0 := hiC ((show SmoothRep.hom i w = 0 from h).trans (map_zero _).symm)
    exact hn (by rw [h0, map_zero])
  have hcone := ht.parabolic Q.L.incl Q.L.levi a Q.L.parabolic Q.L.rational ha
  obtain ⟨pres⟩ := hcone.1
  have hp := hcone.2 pres _ Q.L.radical Q.L.unipotent Q.L.decomposition χ he
  rcases bound Q ha c hc x hx χ he.1 pres hp with h | ⟨h, h0⟩
  · exact Or.inl h
  refine Or.inr ⟨h, ?_⟩
  have hle := normalizedJacquetWeightSpace_le_unitaryJacquetPart Q.L.incl Q.L.levi Q.L.radical
    Q.L.parabolic Q.L.rational Q.L.unipotent Q.L.decomposition ha τ.π he h0
  let U := leviUnitaryJacquetModule Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic Q.L.rational
    Q.L.unipotent Q.L.decomposition ha τ.π
  have hu : IsNormalizedExponentTempered N.D.reductive U := (unitaryJacquetPartTempered F M.G
    M.D.reductive _ _ _ _ Q.L.incl Q.L.levi Q.L.radical a Q.L.parabolic Q.L.rational
    Q.L.unipotent Q.L.decomposition ha τ.π ht).2
  let D := C.subrepresentation W
  let k : D.representation.IntertwiningMap C.representation := SmoothRep.hom (C.subtype W)
  let m : D.representation.IntertwiningMap U.representation := {
    toLinearMap := ((SmoothRep.hom i).toLinearMap.comp k.toLinearMap).codRestrict
      (unitaryJacquetPart Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic Q.L.rational
        Q.L.unipotent Q.L.decomposition ha τ.π).toSubmodule (fun v => hle (hmap v.val v.property))
    isIntertwining' := fun g => LinearMap.ext fun v => Subtype.ext
      (LinearMap.congr_fun (((SmoothRep.hom i).comp k).isIntertwining' g) v) }
  have hm : Function.Injective m := fun _ _ h => (C.subtype_injective W)
    (hiC (congrArg Subtype.val h))
  have hD : IsNormalizedExponentTempered N.D.reductive D := hu.of_injective_intertwining m hm
  let : B.representation.IsIrreducible := hi
  apply hD.of_surjective_intertwining ((SmoothRep.hom q).comp k)
  refine (Representation.IsIrreducible.surjective_or_eq_zero _).resolve_right ?_
  intro heq
  exact hn (congrArg (fun f : D.representation.IntertwiningMap B.representation => f ⟨w, hw⟩) heq)

end Contraction

/-- Use a single weak bound on both parabolics, keeping the equality case on the first. -/
theorem contractingReduction : ContractingReduction.{u} := by
  intro charts F _ _ _ _ _ M N hM hN Q hd
  let : NonarchimedeanGroup (rationalPoints N.G) := Plancherel.rationalPoints_nonarchimedeanGroup N.G
  obtain ⟨R, z, hr, hq, hs⟩ := charts hM hN Q hd
  refine ⟨R, z, hr, fun τ _ B hB hi => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨d, ha, he⟩ := Contraction.factor Q z hq τ B hB hi h
    rcases he with hl | ⟨_, ht⟩
    · exact Or.inr ⟨d, hl, ha⟩
    · exact Or.inl ht
  · intro h
    obtain ⟨d, ha, he⟩ := Contraction.factor R z⁻¹ hs τ B hB hi h
    have hle : ‖(d : ℂ)‖ ≤ 1 := he.elim (fun e => e.le) (fun e => e.1.le)
    refine ⟨(d : ℂ)⁻¹, ?_, fun v => ?_⟩
    · change 1 ≤ ‖(d : ℂ)⁻¹‖
      rw [norm_inv]
      exact one_le_inv₀ (norm_pos_iff.mpr d.ne_zero) |>.mpr hle
    · have h' := ha (B.representation z.val v)
      change B.representation z.val⁻¹ (B.representation z.val v) = _ at h'
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h'
      exact (inv_smul_smul₀ d.ne_zero (B.representation z.val v)).symm.trans
        (congrArg ((d : ℂ)⁻¹ • ·) h'.symm)

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
