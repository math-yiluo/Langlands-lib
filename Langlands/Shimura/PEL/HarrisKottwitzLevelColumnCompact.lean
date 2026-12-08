import Langlands.Shimura.PEL.HarrisKottwitzLevelColumn
import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbert
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-! # The compact-finite space of a closed real column -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzReal Langlands.Archimedean Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.TraceFormula.IsotypicTrace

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
local notation "Kc" => harrisUnitaryCompact n (E →+* ℝ) C.distinguished
local notation "ι" => (harrisNormOnePairInclusion D C).groupHom
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)

variable {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {J : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (T : D.AutomorphicTensorFactors C J.toForms)

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem normOneStabilizer_mem_compact
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) (k : Kc) : (ι k).val ∈ D.archimedeanCompact C := by
  refine ⟨(ι k).prop, ?_⟩
  change (harrisNormOneCompactHom D C k).val ∈ ((s).baseChange ℝ).multiplier.ker
  rw [← D.normOne_eq_multiplierKer C hr]
  exact (harrisNormOneCompactHom D C k).prop

private def normOneStabilizerToAdelic
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (hKinf : K₀.comap (ofInfinite ℚ G).toMonoidHom = D.infiniteArchimedeanCompact C) :
    Kc →* K₀.comap (ofInfinite ℚ G).toMonoidHom :=
  (D.infiniteAdelicPointsContinuousEquiv.symm.toMonoidHom.comp
    ((normOne s).subtype.comp (harrisNormOneCompactHom D C))).codRestrict _ fun k => by
      rw [hKinf]
      change D.infiniteAdelicPointsContinuousEquiv (D.infiniteAdelicPointsContinuousEquiv.symm
        (harrisNormOneCompactHom D C k).val) ∈ D.archimedeanCompact C
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact normOneStabilizer_mem_compact D C hr k

private theorem normOneStabilizerToAdelic_surjective
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (hKinf : K₀.comap (ofInfinite ℚ G).toMonoidHom = D.infiniteArchimedeanCompact C) :
    Function.Surjective (normOneStabilizerToAdelic D C hr hKinf) := by
  intro k
  let kR := D.infiniteAdelicPointsContinuousEquiv k.val
  have hk : kR ∈ D.archimedeanCompact C := by
    change k.val ∈ D.infiniteArchimedeanCompact C
    rw [← hKinf]
    exact k.prop
  let k' : D.archimedeanCentralizer C := ⟨kR, hk.1⟩
  have hn := Nat.zero_lt_of_lt D.rank_gt_one
  refine ⟨harrisCompactProjection D C hn k', Subtype.ext ?_⟩
  change D.infiniteAdelicPointsContinuousEquiv.symm
    (harrisNormOneCompactHom D C (harrisCompactProjection D C hn k')).val = k.val
  rw [harrisNormOneCompactHom_projection]
  have hkR : kR ∈ normOne s := by
    rw [D.normOne_eq_multiplierKer C hr]
    exact hk.2
  have hnorm : (normalized s kR).val = kR := by
    change (scalarPoint s (scale s kR))⁻¹ * kR = kR
    rw [show scale s kR = 1 from scale_normOne s ⟨kR, hkR⟩, map_one, inv_one, one_mul]
  change D.infiniteAdelicPointsContinuousEquiv.symm (normalized s kR).val = k.val
  rw [hnorm]
  exact D.infiniteAdelicPointsContinuousEquiv.symm_apply_apply _

/-- The norm-one real action on the closed column, obtained by restriction from
the automorphic Hilbert space. -/
def AutomorphicTensorFactors.columnNormOneAction (q : T.finite)
    (hW : ∀ g : G₁, ∀ x ∈ T.hilbertColumn D C q,
      D.harrisNormOneRightAction hG g x ∈ T.hilbertColumn D C q) :
    G₁ →* (T.hilbertColumn D C q →L[ℂ] T.hilbertColumn D C q) :=
  restrictAction (D.harrisNormOneRightAction hG) (T.hilbertColumn D C q) hW

/-- Real compact translations act on the archimedean factor of a tensor column. -/
theorem AutomorphicTensorFactors.columnMap_compact
    (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) (q : T.finite) (k : Kc)
    (u : T.archimedean) :
    D.harrisNormOneRightAction hG (harrisNormOneCompactHom D C k) (T.archimedeanHilbertSlice q u) =
      T.archimedeanHilbertSlice q (T.compactAction (ι k) u) := by
  let t := u ⊗ₜ[ℂ] q
  obtain ⟨y, hy, hyForms⟩ := J.compactTransport (ι k).val
    (normOneStabilizer_mem_compact D C hr k) (T.realization t)
  have hyt : y = T.realization ((T.compactAction (ι k)).rTensor T.finite t) :=
    J.injective (hyForms.trans (T.intertwinesCompact (ι k) t).symm)
  exact hy.symm.trans (congrArg Subtype.val hyt)

set_option maxHeartbeats 4600000 in
/-- The finite vectors of the column for the norm-one compact group are precisely
the realized archimedean tensor factor. -/
theorem AutomorphicTensorFactors.exists_columnCompactEquiv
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
    let π := T.columnNormOneAction D C q hW
    let τ := harrisNormOneCompactAction D C π
    ∃ e : T.archimedean ≃ₗ[ℂ] (FiniteVectors.subrepresentation τ).toSubmodule,
      (∀ u, ((e u).val : L₂) = T.archimedeanHilbertSlice q u) ∧
      ∀ k u, e (T.compactAction (ι k) u) = FiniteVectors.representation τ k (e u) := by
  let W := T.hilbertColumn D C q
  let π := T.columnNormOneAction D C q hW
  let τ := harrisNormOneCompactAction D C π
  let U := (FiniteVectors.subrepresentation τ).toSubmodule
  let j := normOneStabilizerToAdelic D C hr hKinf
  let ρ := ((canonicalL2RightAction ℚ G centralSplitTorusCharacter hG).comp
      (ofInfinite ℚ G).toMonoidHom).comp (K₀.comap (ofInfinite ℚ G).toMonoidHom).subtype
  let i : τ.IntertwiningMap (ρ.comp j) :=
    ⟨W.subtype, fun k => LinearMap.ext fun x => rfl⟩
  have hf (x : W) : FiniteVectors.IsFiniteVector τ x ↔
      (x : L₂) ∈ canonicalL2FiniteSubmodule hG K₀ := by
    have horb : Set.range (fun k : Kc => (ρ.comp j) k (x : L₂)) =
        Set.range (fun k => ρ k (x : L₂)) := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨j k, rfl⟩
      · rintro ⟨k, rfl⟩
        obtain ⟨l, rfl⟩ := normOneStabilizerToAdelic_surjective D C hr hKinf k
        exact ⟨l, rfl⟩
    have h := FiniteVectors.isFiniteVector_map_iff i Subtype.val_injective x
    change Module.Finite ℂ (Submodule.span ℂ (Set.range fun k : Kc => (ρ.comp j) k (x : L₂))) ↔
      FiniteVectors.IsFiniteVector τ x at h
    rw [horb] at h
    exact h.symm.trans ⟨fun hx => ⟨hx, hWs x.prop⟩, fun hx => hx.1⟩
  let col := T.archimedeanHilbertSlice q
  let l : T.archimedean →ₗ[ℂ] W :=
    col.codRestrict W fun u => subset_closure (show col u ∈ LinearMap.range col from ⟨u, rfl⟩)
  let f : T.archimedean →ₗ[ℂ] U := l.codRestrict U fun u => by
    have hu : col u ∈ LinearMap.range col := ⟨u, rfl⟩
    exact (hf (l u)).mpr (hWf ▸ hu).2
  have hfi : Function.Injective f := fun u v huv => T.columnMap_injective D C hq
    (congrArg (fun x : U => ((x : W) : L₂)) huv)
  have hfs : Function.Surjective f := by
    intro x
    have hx : ((x : W) : L₂) ∈ W ⊓ canonicalL2FiniteSubmodule hG K₀ :=
      ⟨x.val.prop, (hf x.val).mp x.prop⟩
    obtain ⟨u, hu⟩ := hWf ▸ hx
    exact ⟨u, Subtype.ext (Subtype.ext hu)⟩
  refine ⟨LinearEquiv.ofBijective f ⟨hfi, hfs⟩, fun _ => rfl, ?_⟩
  intro k u
  apply Subtype.ext
  apply Subtype.ext
  exact (T.columnMap_compact D C hr q k u).symm

end Langlands.Shimura.CentralSimpleUnitaryData
