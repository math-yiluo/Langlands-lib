import Langlands.Representation.Archimedean.GKHilbertIrreducibility
import Langlands.Shimura.PEL.HarrisKottwitzLevelColumnDerivative
import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm
import Langlands.Shimura.Unitary.SimilitudeAutomorphicUnitaryFactors

/-! # The norm-one Hilbert realization of the archimedean factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory NumberField Topology
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3500000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzReal Langlands.Archimedean Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.TraceFormula.IsotypicTrace

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem continuous_isometricAction {G H : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (π : G →* (H →L[ℂ] H)) (hπ : ∀ x, Continuous (fun g => π g x))
    (hnorm : ∀ g x, ‖π g x‖ = ‖x‖) : IsContinuousRepresentation π := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g, x⟩
  change Tendsto (fun p : G × H => π p.1 p.2) (𝓝 (g, x)) (𝓝 (π g x))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun p : G × H => ‖p.2 - x‖ + ‖π p.1 x - π g x‖)
      (𝓝 (g, x)) (𝓝 0) := by
    have hc : Continuous (fun p : G × H => ‖p.2 - x‖ + ‖π p.1 x - π g x‖) :=
      (continuous_snd.sub continuous_const).norm.add
        (((hπ x).comp continuous_fst).sub continuous_const).norm
    simpa only [sub_self, norm_zero, add_zero] using hc.tendsto (g, x)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun p => ?_) h
  calc
    _ = ‖π p.1 (p.2 - x) + (π p.1 x - π g x)‖ := by rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖π p.1 (p.2 - x)‖ + ‖π p.1 x - π g x‖ := norm_add_le _ _
    _ = _ := by rw [hnorm]

private theorem admissible_of_finitePart_equiv {K H V : Type} [Group K] [TopologicalSpace K]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ K H} {κ : Representation ℂ K V}
    (e : V ≃ₗ[ℂ] (FiniteVectors.subrepresentation τ).toSubmodule)
    (he : ∀ k v, e (κ k v) = FiniteVectors.representation τ k (e v))
    (hadm : IsAdmissibleGKModule κ) : IsAdmissibleGKModule τ := by
  intro m aK haK
  let U := (FiniteVectors.subrepresentation τ).toSubmodule
  let j : V →ₗ[ℂ] H := U.subtype.comp e.toLinearMap
  have hj (k : K) (v : V) : j (κ k v) = τ k (j v) := congrArg Subtype.val (he k v)
  have : Module.Finite ℂ (gkIntertwiners κ m aK) := hadm m aK haK
  let push : gkIntertwiners κ m aK →ₗ[ℂ] gkIntertwiners τ m aK :=
    { toFun := fun f => ⟨j.comp f.val, fun k x => by
        rw [LinearMap.comp_apply, f.prop k x, hj]
        rfl⟩
      map_add' := fun f g => Subtype.ext (LinearMap.comp_add f.val g.val j)
      map_smul' := fun c f => Subtype.ext (LinearMap.comp_smul j c f.val) }
  refine Module.Finite.of_surjective push ?_
  intro f
  let ρ := KFiniteDual.matrixRep aK
  let A : ρ.IntertwiningMap τ := ⟨f.val, fun k => LinearMap.ext (f.prop k)⟩
  have hval (x : Fin m → ℂ) : f.val x ∈ U := by
    have hx : FiniteVectors.IsFiniteVector ρ x :=
      Submodule.finiteDimensional_of_le (S₂ := ⊤) le_top
    exact hx.map A
  let B : (Fin m → ℂ) →ₗ[ℂ] V := e.symm.toLinearMap.comp (f.val.codRestrict U hval)
  have hB (k : K) (x : Fin m → ℂ) : B (Matrix.mulVec (aK k) x) = κ k (B x) := by
    apply e.injective
    rw [he]
    apply Subtype.ext
    change (e (B (Matrix.mulVec (aK k) x))).val = τ k (e (B x)).val
    simp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.codRestrict_apply]
    exact f.prop k x
  refine ⟨⟨B, hB⟩, Subtype.ext (LinearMap.ext fun x => ?_)⟩
  change (e (B x)).val = f.val x
  simp [B]

private theorem irreducible_of_realDerivatives {G K S L H V : Type}
    [Group G] [Group K] [AddCommGroup S] [Module ℝ S] [LieRing L] [LieAlgebra ℂ L]
    [Module ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] (R : ComplexRealForm S L)
    (π : G →* (H →L[ℂ] H)) (iK : K →* G)
    (κ : Representation ℂ K V) (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (j : V →ₗ[ℂ] H)
    (hξ : IsIrreducibleGKModule κ ξ) (hji : Function.Injective j) (hjD : DenseRange j)
    (hinner : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hjK : ∀ k u, j (κ k u) = π (iK k) (j u))
    (path : S → ℝ → G)
    (hdiff : ∀ Y u, HasDerivAt (fun t : ℝ => π (path Y t) (j u)) (j (ξ (R.incl Y) u)) 0)
    (hfin : let τ := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (π.comp iK)
      ∀ x, FiniteVectors.IsFiniteVector τ x ↔ x ∈ LinearMap.range j) :
    IsTopologicallyIrreducible π := by
  let τ : Representation ℂ K H := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    (π.comp iK)
  let : Nontrivial V := hξ.1
  refine ⟨hji.nontrivial, fun M hM hMi => ?_⟩
  let : CompleteSpace M := hM.completeSpace_coe
  let B : Submodule ℂ V := M.comap j
  have hBK (k : K) (u : V) (hu : u ∈ B) : κ k u ∈ B := by
    change j (κ k u) ∈ M
    rw [hjK]
    exact hMi (iK k) (j u) hu
  have hBR (Y : S) (u : V) (hu : u ∈ B) : ξ (R.incl Y) u ∈ B := by
    let p : H →L[ℝ] H := M.starProjection.restrictScalars ℝ
    have hpath : p ∘ (fun t => π (path Y t) (j u)) =
        (fun t => π (path Y t) (j u)) := by
      funext t
      change M.starProjection (π (path Y t) (j u)) = π (path Y t) (j u)
      exact Submodule.starProjection_eq_self_iff.mpr (hMi (path Y t) (j u) hu)
    have hd := p.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdiff Y u)
    rw [hpath] at hd
    change j (ξ (R.incl Y) u) ∈ M
    rw [← hd.unique (hdiff Y u)]
    exact M.starProjection_apply_mem _
  have hBL (Y : L) (u : V) (hu : u ∈ B) : ξ Y u ∈ B := by
    rw [← R.incl_re_add_I_smul_incl_im Y, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply]
    exact B.add_mem (hBR _ u hu) (B.smul_mem _ (hBR _ u hu))
  rcases hξ.2 B hBK hBL with hB | hB
  · left
    let P : τ.IntertwiningMap τ :=
      ⟨M.starProjection.toLinearMap, fun k => LinearMap.ext fun x => by
        change M.starProjection (π (iK k) x) = π (iK k) (M.starProjection x)
        exact starProjection_commutes_of_invariant π M hM hMi hinner (iK k) x⟩
    have hz (u : V) : M.starProjection (j u) = 0 := by
      have hu : FiniteVectors.IsFiniteVector τ (j u) := (hfin _).mpr ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := (hfin (P (j u))).mp (hu.map P)
      have hvB : v ∈ B := by
        change j v ∈ M
        rw [hv]
        exact M.starProjection_apply_mem _
      rw [hB, Submodule.mem_bot] at hvB
      change j v = M.starProjection (j u) at hv
      rw [← hv, hvB, map_zero]
    have hzero (x : H) : M.starProjection x = 0 :=
      hjD.induction_on x (isClosed_eq M.starProjection.continuous continuous_const) hz
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact (Submodule.starProjection_eq_self_iff.mpr hx).symm.trans (hzero x)
  · right
    exact Submodule.eq_top_iff'.mpr fun x => hjD.induction_on x hM fun u =>
      show u ∈ B by rw [hB]; exact Submodule.mem_top

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "G₁" => normOne s
local notation "I" => E →+* ℝ
local notation "Kc" => harrisUnitaryCompact n I C.distinguished
local notation "L₁" => HarrisUnitaryLieAlgebra n I
local notation "incl₁" => harrisNormOnePairInclusion D C
local notation "P₁" => harrisUnitaryStabilizerPair n I C.distinguished
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)

variable {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {J : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (T : D.AutomorphicTensorFactors C J.toForms)

omit [Module.Finite ℚ A] in
private theorem column_restricted_admissible (hD : D.IsDivision) :
    IsAdmissibleGKModule (T.compactAction.comp (incl₁).groupHom) := by
  intro m aK haK
  have hn := Nat.zero_lt_of_lt D.rank_gt_one
  let p := harrisCompactProjection D C hn
  let η' := aK.comp p
  have hη' : Continuous η' := haK.comp (continuous_harrisCompactProjection D C hn)
  have : Module.Finite ℂ (gkIntertwiners T.compactAction m η') :=
    T.archimedeanAdmissible m η' hη'
  have hk (k : D.archimedeanCentralizer C) :
      D.positiveRealScalarStabilizer C (harrisCompactScalar D C k) * (incl₁).groupHom (p k) = k := by
    apply Subtype.ext
    change scalarPoint s (harrisCompactScalar D C k).val * ((incl₁).groupHom (p k)).val = k.val
    rw [harrisCompactScalar_val, harrisCompactProjection_inclusion]
    exact scalarPoint_mul_normalized s k.val
  have hK (k : D.archimedeanCentralizer C) :
      T.compactAction k = T.compactAction ((incl₁).groupHom (p k)) := by
    conv_lhs => rw [← hk k, map_mul, (T.positiveRealScalar_trivial hD).1, one_mul]
  let f : gkIntertwiners (T.compactAction.comp (incl₁).groupHom) m aK →ₗ[ℂ]
      gkIntertwiners T.compactAction m η' :=
    Submodule.inclusion (by
      intro B hB k x
      exact (hB (p k) x).trans (congrArg (fun U : Module.End ℂ T.archimedean => U (B x)) (hK k).symm))
  exact Module.Finite.of_injective f (Submodule.inclusion_injective _)

omit [Module.Finite ℚ A] in
private theorem column_restricted_irreducible (hD : D.IsDivision) :
    IsIrreducibleGKModule (T.compactAction.comp (incl₁).groupHom)
      (T.lieAction.comp (incl₁).lieHom) := by
  have h := T.unitaryRestriction_irreducible (Nat.zero_lt_of_lt D.rank_gt_one) hD
  let e := harrisUnitaryCompactComparison n I C.distinguished
  refine ⟨h.1, fun U hK hL => h.2 U ?_ hL⟩
  intro k x hx
  change T.compactAction ((unitaryArchimedeanPairInclusion D C).groupHom k) x ∈ U
  have he : (unitaryArchimedeanPairInclusion D C).groupHom k = (incl₁).groupHom (e.symm k) := by
    apply Subtype.ext
    rfl
  rw [he]
  exact hK (e.symm k) x hx

/-- Transport the norm-one Lie action on the archimedean factor along the
equivalence with the compact-finite part of its column. -/
def AutomorphicTensorFactors.columnLieAction {H : Type} [AddCommGroup H] [Module ℂ H]
    (e : T.archimedean ≃ₗ[ℂ] H) : L₁ →ₗ⁅ℂ⁆ Module.End ℂ H :=
  e.lieConj.toLieHom.comp (T.lieAction.comp (incl₁).lieHom)

set_option maxHeartbeats 10000000 in
/-- The closed column realizes the archimedean factor on the norm-one group.
The identifications are isometric on the Hilbert space and intertwine the
compact and Lie actions on the finite vectors. -/
theorem AutomorphicTensorFactors.exists_columnNormOneRepresentation
    [CompactSpace (CanonicalQuotient ℚ G)] (hD : D.IsDivision)
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (hKinf : K₀.comap (ofInfinite ℚ G).toMonoidHom = D.infiniteArchimedeanCompact C)
    (q : T.finite) (hq : q ≠ 0)
    (hW : ∀ g : G₁, ∀ x ∈ T.hilbertColumn D C q,
      D.harrisNormOneRightAction hG g x ∈ T.hilbertColumn D C q)
    (hWs : T.hilbertColumn D C q ≤ Langlands.smoothVectors
      ((canonicalL2RightAction ℚ G centralSplitTorusCharacter hG).comp
        (ofFinite ℚ G).toMonoidHom))
    (hWf : T.hilbertColumn D C q ⊓ canonicalL2FiniteSubmodule hG K₀ =
      LinearMap.range (T.archimedeanHilbertSlice q)) :
    let W := T.hilbertColumn D C q
    let π := T.columnNormOneAction D C q hW
    ∃ (R : NormOneRealRepresentation.{0, 0, 0, 0} D C hr) (a : R.Space ≃ₗᵢ[ℂ] W),
      (∀ g x, a (R.action g x) = π g (a x)) ∧
      ∃ e : T.archimedean ≃ₗ[ℂ]
          (FiniteVectors.subrepresentation (harrisNormOneCompactAction D C R.action)).toSubmodule,
        (∀ u, (a (e u).val : L₂) = T.archimedeanHilbertSlice q u) ∧
        (∀ k u, e (T.compactAction ((incl₁).groupHom k) u) =
          FiniteVectors.representation (harrisNormOneCompactAction D C R.action) k (e u)) ∧
        ∀ Y u, e (T.lieAction ((incl₁).lieHom Y) u) = R.lie Y (e u) := by
  let W := T.hilbertColumn D C q
  let col := T.archimedeanHilbertSlice q
  have hWc : IsClosed (W : Set L₂) := (LinearMap.range col).isClosed_topologicalClosure
  let : CompleteSpace W := hWc.completeSpace_coe
  let π := T.columnNormOneAction D C q hW
  let τ := harrisNormOneCompactAction D C π
  let κ := T.compactAction.comp (incl₁).groupHom
  let ξ := T.lieAction.comp (incl₁).lieHom
  let U := (FiniteVectors.subrepresentation τ).toSubmodule
  obtain ⟨e, he, heK⟩ := T.exists_columnCompactEquiv D C hr hKinf q hq hW hWs hWf
  let j : T.archimedean →ₗ[ℂ] W := U.subtype.comp e.toLinearMap
  have hj (u : T.archimedean) : (j u : L₂) = col u := he u
  have hjK (k : Kc) (u : T.archimedean) : j (κ k u) = τ k (j u) := congrArg Subtype.val (heK k u)
  have hjD : DenseRange j := by
    intro x
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    have hR : Subtype.val '' Set.range j = (LinearMap.range col : Set L₂) := by
      ext y
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, (hj u).symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨j u, ⟨u, rfl⟩, hj u⟩
    rw [hR]
    exact x.prop
  have hinner (g : G₁) (x y : W) : inner ℂ (π g x) (π g y) = inner ℂ x y :=
    inner_canonicalL2RightAction hG _ x.val y.val
  have hnorm (g : G₁) (x : W) : ‖π g x‖ = ‖x‖ := by
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]
  have hcont : IsContinuousRepresentation π := continuous_isometricAction π (fun x => by
    apply continuous_induced_rng.mpr
    exact (continuous_canonicalL2RightAction_orbit hG x.val).comp
      ((ofInfinite ℚ G).continuous.comp
        (D.infiniteAdelicPointsContinuousEquiv.symm.continuous.comp continuous_subtype_val))) hnorm
  let path (Y : L₁) (hY : Y ∈ harrisUnitaryRealForm n I C.distinguished) (t : ℝ) : G₁ :=
    (harrisNormOneGroupChart D C hr).symm (harrisUnitaryExpCurve Y hY t)
  have hdiff (Y : L₁) (hY : Y ∈ harrisUnitaryRealForm n I C.distinguished) (u : T.archimedean) :
      HasDerivAt (fun t : ℝ => π (path Y hY t) (j u)) (j (ξ Y u)) 0 := by
    obtain ⟨X, rfl⟩ := exists_harrisNormOneLieDirection_eq D C Y hY
    have hpath (t : ℝ) : path (harrisNormOneLieDirection D C X) hY t =
        normOnePointsExp D C (t • X) := by
      dsimp only [path]
      rw [← harrisNormOneGroupChart_pointsExp D C hr, MulEquiv.symm_apply_apply]
    let p : L₂ →L[ℝ] W := W.orthogonalProjectionOnto.restrictScalars ℝ
    have hproj (x : W) : p x.val = x := W.orthogonalProjectionOnto_mem_subspace_eq_self x
    have hcalc : HasDerivAt (fun t : ℝ => (π (path (harrisNormOneLieDirection D C X) hY t)
        (j u)).val) (j (ξ (harrisNormOneLieDirection D C X) u)).val 0 := by
      change HasDerivAt (fun t : ℝ => D.harrisNormOneRightAction hG
        (path (harrisNormOneLieDirection D C X) hY t) (j u).val)
        (j (ξ (harrisNormOneLieDirection D C X) u)).val 0
      simp only [hpath, hj, ξ, LieHom.comp_apply, harrisNormOnePairInclusion_lieDirection]
      exact T.columnMap_hasDerivAt D C hD q X u
    have hd := p.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcalc
    exact (by simpa only [Function.comp_def, hproj] using hd)
  have hxi : IsIrreducibleGKModule κ ξ := column_restricted_irreducible D C T hD
  have hI : IsTopologicallyIrreducible π := by
    let realForm := harrisUnitaryLieRealForm n I C.distinguished
    have hreal (Y : _) : realForm.incl Y ∈ harrisUnitaryRealForm n I C.distinguished := by
      change (Y : I → Matrix (Fin n) (Fin n) ℂ) +
        (harrisArchimedeanInvolution n I C.distinguished) (Y : I → Matrix (Fin n) (Fin n) ℂ) = 0
      rw [mem_harrisUnitaryLieModel_iff.mp Y.prop, add_neg_cancel]
    refine irreducible_of_realDerivatives realForm π (harrisNormOneCompactHom D C)
      κ ξ j hxi (Subtype.val_injective.comp e.injective) hjD hinner hjK
      (fun Y => path (realForm.incl Y) (hreal Y)) (fun Y => hdiff _ (hreal Y)) ?_
    change ∀ x : W, FiniteVectors.IsFiniteVector τ x ↔ x ∈ LinearMap.range j
    intro x
    constructor
    · intro hx
      obtain ⟨u, hu⟩ := e.surjective ⟨x, hx⟩
      exact ⟨u, congrArg Subtype.val hu⟩
    · rintro ⟨u, rfl⟩
      exact (e u).prop
  let ξW : L₁ →ₗ⁅ℂ⁆ Module.End ℂ U := T.columnLieAction D C e
  have heL (Y : L₁) (u : T.archimedean) : ξW Y (e u) = e (ξ Y u) := by
    change e (ξ Y (e.symm (e u))) = e (ξ Y u)
    rw [LinearEquiv.symm_apply_apply]
  have heK' (k : Kc) (x : U) : e.symm (FiniteVectors.representation τ k x) = κ k (e.symm x) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((heK k (e.symm x)).trans (congrArg (FiniteVectors.representation τ k)
      (e.apply_symm_apply x))).symm
  have hGK : (P₁).IsGKModule (FiniteVectors.representation τ) ξW :=
    isGKModule_of_equiv e.symm heK'
      (harrisNormOneGKRestriction D C T.compactAction T.lieAction T.isGKModule)
  let R : NormOneRealRepresentation.{0, 0, 0, 0} D C hr :=
    { Space := W
      action := π
      continuous_action := hcont
      irreducible := hI
      admissible := admissible_of_finitePart_equiv e heK (column_restricted_admissible D C T hD)
      lie := ξW
      isGKModule := hGK
      differentiates := fun Y hY x => by
        obtain ⟨u, rfl⟩ := e.surjective x
        rw [heL]
        exact hdiff Y hY u }
  exact ⟨R, LinearIsometryEquiv.refl ℂ W, fun _ _ => rfl, e, he, heK, fun Y u => (heL Y u).symm⟩

end Langlands.Shimura.CentralSimpleUnitaryData
