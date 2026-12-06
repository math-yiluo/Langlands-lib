import Langlands.Representation.Archimedean.RelativeCohomologyTensorIntertwiners
import Langlands.Shimura.PEL.HarrisPacketSummandRestriction
import Langlands.Shimura.PEL.HarrisKottwitzNormOneGK
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.Unitary.HarrisUnitaryBall

/-! # Degree-zero cohomology and square-integrable Harris summands -/

noncomputable section

open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] (P : HarishChandraPair K L)
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  (τ : Representation ℂ K W) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- In degree zero a nonzero tensor cocycle maps the coefficient dual onto the
irreducible first factor. -/
theorem finiteDimensional_of_tensorCocycle_ne_zero (hirr : IsIrreducibleGKModule ρ π)
    {f : P.cocycles (ρ.tprod τ) (lieTensorRepresentation π σ) 0}
    (hf : f ≠ 0) : FiniteDimensional ℂ V := by
  let e : Fin 0 → L := Fin.elim0
  let t : V ⊗[ℂ] W := f.val e
  have ht : t ≠ 0 := by
    intro h
    apply hf
    apply Subtype.ext
    ext x
    have hx : x = e := Subsingleton.elim _ _
    simpa [hx, t] using h
  have hK (k : K) : (ρ.tprod τ) k t = t := by
    have h := (Submodule.mem_inf.mp (Submodule.mem_inf.mp f.prop).1).2
    change ∀ (k : K) (x : Fin 0 → L),
      f.val (fun i => P.ad k (x i)) = (ρ.tprod τ) k (f.val x) at h
    have he : (fun i => P.ad k (e i)) = e := Subsingleton.elim _ _
    simpa only [he, t] using (h k e).symm
  have hL (X : L) : lieTensorRepresentation π σ X t = 0 := by
    have h := LinearMap.mem_ker.mp (Submodule.mem_inf.mp f.prop).2
    have hX := congrFun h (fun _ : Fin (0 + 1) => X)
    have he (j : Fin (0 + 1)) : Fin.removeNth j (fun _ => X) = e := Subsingleton.elim _ _
    simpa [chevalleyEilenbergDifferential_apply, Fin.sum_univ_one, he, t] using hX
  let H : V ⊗[ℂ] W ≃ₗ[ℂ] (Module.Dual ℂ W →ₗ[ℂ] V) :=
    TensorProduct.comm ℂ V W ≪≫ₗ
      TensorProduct.congr (Module.evalEquiv ℂ W) (LinearEquiv.refl ℂ V) ≪≫ₗ
      dualTensorHomEquiv ℂ (Module.Dual ℂ W) V
  have H_tmul (v : V) (w : W) (l : Module.Dual ℂ W) :
      H (v ⊗ₜ[ℂ] w) l = l w • v := by simp [H]
  have H_action (k : K) (z : V ⊗[ℂ] W) (l : Module.Dual ℂ W) :
      H ((ρ.tprod τ) k z) (τ.dual k l) = ρ k (H z l) := by
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      have hinv : τ k⁻¹ (τ k w) = w := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, H_tmul, map_smul,
        Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, hinv]
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  have H_lie (X : L) (z : V ⊗[ℂ] W) (l : Module.Dual ℂ W) :
      H (lieTensorRepresentation π σ X z) l = π X (H z l) + H z (l.comp (σ X)) := by
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [lieTensorRepresentation_tmul, map_add, LinearMap.add_apply, H_tmul,
        map_smul, LinearMap.comp_apply]
    | add z z' hz hz' =>
      simp only [map_add, LinearMap.add_apply, hz, hz']
      abel
  have hstableK (k : K) : ∀ v ∈ LinearMap.range (H t), ρ k v ∈ LinearMap.range (H t) := by
    rintro _ ⟨l, rfl⟩
    exact ⟨τ.dual k l, by simpa only [hK] using H_action k t l⟩
  have hstableL (X : L) : ∀ v ∈ LinearMap.range (H t), π X v ∈ LinearMap.range (H t) := by
    rintro _ ⟨l, rfl⟩
    refine ⟨-(l.comp (σ X)), ?_⟩
    have h := H_lie X t l
    rw [hL, map_zero, LinearMap.zero_apply] at h
    rw [map_neg, eq_comm, eq_neg_iff_add_eq_zero]
    exact h.symm
  have hrange : LinearMap.range (H t) = ⊤ := by
    rcases hirr.2 _ hstableK hstableL with h | h
    · exact (ht (H.map_eq_zero_iff.mp (LinearMap.range_eq_bot.mp h))).elim
    · exact h
  exact Module.Finite.of_surjective (H t) (LinearMap.range_eq_top.mp hrange)

/-- An irreducible infinite-dimensional first factor has zero tensor cohomology
in degree zero for every finite-dimensional coefficient. -/
theorem finrank_tensorCohomology_zero_of_infiniteDimensional
    (hirr : IsIrreducibleGKModule ρ π) (hinf : ¬ FiniteDimensional ℂ V) :
    Module.finrank ℂ (P.tensorCohomology ρ π τ σ 0) = 0 := by
  have : Subsingleton (P.cocycles (ρ.tprod τ) (lieTensorRepresentation π σ) 0) :=
    subsingleton_of_forall_eq 0 fun f =>
      by_contradiction fun hf => hinf (P.finiteDimensional_of_tensorCocycle_ne_zero τ σ hirr hf)
  exact Module.finrank_zero_of_subsingleton

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.Shimura

open Set _root_.Topology

variable {n : ℕ} {I : Type*} [DecidableEq I] (d : I)

local notation "B" => Matrix (Fin n) (Fin n) ℂ
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "σ₀" => harrisArchimedeanInvolution n Unit ()
local notation "G" => HarrisUnitaryGroup n I d
local notation "G₀" => HarrisUnitaryGroup n Unit ()

/-- Projection to the distinguished real unitary group, represented with a
singleton place set. -/
def harrisUnitaryDistinguishedProjection : G →* G₀ where
  toFun g := by
    let u : (Unit → B)ˣ := MulEquiv.piUnits.symm fun _ => MulEquiv.piUnits g.val d
    refine ⟨u, (σ₀).mem_unitary_iff u |>.mpr ?_⟩
    funext i
    cases i
    have hg := congrFun ((σ).mem_unitary_iff g.val |>.mp g.prop) d
    change g.val.val d * signatureAdjoint n (if d = d then n - 1 else n) (g.val.val d) = 1 at hg
    change g.val.val d * signatureAdjoint n (if () = () then n - 1 else n) (g.val.val d) = 1
    rw [ite_eq_left (show d = d from rfl)] at hg
    exact hg
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_harrisUnitaryDistinguishedProjection :
    Continuous (harrisUnitaryDistinguishedProjection (n := n) d) := by
  let e := ContinuousMulEquiv.piUnits (M := fun _ : I => B)
  let e₀ := ContinuousMulEquiv.piUnits (M := fun _ : Unit => B)
  have he : Continuous (fun g : G => e g.val d) :=
    (continuous_apply d).comp (e.continuous.comp continuous_subtype_val)
  have hpi : Continuous (fun g : G => fun _ : Unit => e g.val d) := continuous_pi fun _ => he
  exact (e₀.symm.continuous.comp hpi).subtype_mk _

theorem surjective_harrisUnitaryDistinguishedProjection :
    Function.Surjective (harrisUnitaryDistinguishedProjection (n := n) d) := by
  intro g
  let a := MulEquiv.piUnits g.val ()
  let u := MulEquiv.piUnits.symm fun i => if i = d then a else 1
  have hu : u ∈ (σ).unitary := by
    apply (σ).mem_unitary_iff u |>.mpr
    funext i
    change (↑(if i = d then a else 1) : B) *
      signatureAdjoint n (if i = d then n - 1 else n) (↑(if i = d then a else 1) : B) = 1
    by_cases hi : i = d
    · have hg := congrFun ((σ₀).mem_unitary_iff g.val |>.mp g.prop) ()
      change (a : B) * signatureAdjoint n (n - 1) a = 1 at hg
      simpa only [ite_eq_left hi] using hg
    · simp [hi]
  refine ⟨⟨u, hu⟩, Subtype.ext (Units.ext ?_)⟩
  funext i
  cases i
  change (↑(if d = d then a else 1) : B) = (a : B)
  simp

private theorem noncompactSpace_harrisUnitarySingleton (r : ℕ) (hr : 0 < r) :
    NoncompactSpace (HarrisUnitaryGroup (r + 1) Unit ()) where
  noncompact_univ hG := by
    let G₁ := HarrisUnitaryGroup (r + 1) Unit ()
    let f : G₁ → (Fin r → ℂ) := fun g => (g • harrisBallOrigin r).val
    have hAction : Continuous (fun p : G₁ × HarrisNegativeBall r => p.1 • p.2) :=
      continuous_harrisBallAction (d := ())
    have hPair : Continuous (fun g : G₁ => (g, harrisBallOrigin r)) :=
      continuous_id.prodMk continuous_const
    have hOrbit : Continuous (fun g : G₁ => g • harrisBallOrigin r) := hAction.comp hPair
    have hVal : Continuous (Subtype.val : HarrisNegativeBall r → Fin r → ℂ) :=
      continuous_subtype_val
    have hf : Continuous f := hVal.comp hOrbit
    have hrange : Set.range f = harrisNegativeBallSet r := by
      ext z
      constructor
      · rintro ⟨g, rfl⟩
        exact (g • harrisBallOrigin r).prop
      · intro hz
        exact ⟨harrisBallSection Unit () ⟨z, hz⟩, congrArg Subtype.val
          (harrisBallSection_smul_origin (I := Unit) (d := ()) ⟨z, hz⟩)⟩
    have hc : IsCompact (harrisNegativeBallSet r) := by
      rw [← hrange, ← Set.image_univ]
      exact hG.image hf
    have hu := isClopen_iff.mp ⟨hc.isClosed, isOpen_harrisNegativeBallSet r⟩
    have hn : (harrisNegativeBallSet r).Nonempty :=
      ⟨(harrisBallOrigin r).val, (harrisBallOrigin r).prop⟩
    let j : Fin r := ⟨0, hr⟩
    let z : Fin r → ℂ := Pi.single j 1
    have hj : ¬ z ∈ harrisNegativeBallSet r := by
      change ¬ (∑ i, Complex.normSq (z i)) < 1
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [z, Pi.single_eq_of_ne hij])
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp [z]
    exact hj ((hu.resolve_left hn.ne_empty).symm ▸ Set.mem_univ _)

/-- The unitary matrix group of Harris signature is noncompact for rank greater
than one. Its distinguished factor has a positive-dimensional negative-line ball. -/
theorem noncompactSpace_harrisUnitaryGroup (hn : 1 < n) : NoncompactSpace G where
  noncompact_univ hG := by
    have hNC : NoncompactSpace G₀ := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero (show n ≠ 0 by omega)
      rw [hr]
      exact noncompactSpace_harrisUnitarySingleton r (by omega)
    apply hNC.noncompact_univ
    have hf := continuous_harrisUnitaryDistinguishedProjection (n := n) d
    have hs := surjective_harrisUnitaryDistinguishedProjection (n := n) d
    simpa only [Set.image_univ, hs.range_eq] using hG.image hf

end Langlands.Shimura

namespace Langlands.Shimura.KottwitzReal

open NumberField _root_.Algebra MeasureTheory Set _root_.Topology
open scoped BigOperators ENNReal
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "H" => ↥((multiplier σ).ker)
local notation "K∞" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra
local notation "I" => E →+* ℝ

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩

variable (D) in
/-- The multiplier-one group surjects continuously onto the noncompact unitary matrix
group in the real chart, and is therefore noncompact. -/
theorem noncompactSpace_harrisMultiplierOne
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) : NoncompactSpace H := by
  have hrank := C.rank_gt_one
  let e := harrisRealChartHomeomorph D C
  let σm := harrisArchimedeanInvolution n I C.distinguished
  have hν (g : G) : σm.multiplier (e g) = multiplier σ g :=
    C.realSimilitudesEquiv_multiplier D.totallyRealBasis g
  let f : H → HarrisUnitaryGroup n I C.distinguished :=
    fun g => σm.unitaryEquivKernel.symm ⟨e g.val, (hν g.val).trans g.prop⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous fun g : H => (e g.val).val.1
    exact continuous_fst.comp (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val))
  have hs : Function.Surjective f := by
    intro g
    let x := e.symm (σm.unitaryInclusion g)
    have hx : multiplier σ x = 1 := by
      rw [← hν x]
      change σm.multiplier (e (e.symm (σm.unitaryInclusion g))) = 1
      rw [e.apply_symm_apply]
      rfl
    refine ⟨⟨x, hx⟩, ?_⟩
    apply σm.unitaryEquivKernel.injective
    change σm.unitaryEquivKernel (σm.unitaryEquivKernel.symm _) = _
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext (e.apply_symm_apply _)
  have hNC : NoncompactSpace (HarrisUnitaryGroup n I C.distinguished) := by
    exact noncompactSpace_harrisUnitaryGroup C.distinguished hrank
  refine ⟨fun h => hNC.noncompact_univ ?_⟩
  simpa only [Set.image_univ, hs.range_eq] using h.image hf

variable (P : RealRepresentation.{u,v,w,h} D C) (S : Submodule ℂ P.finitePart.toSubmodule)

/-- Every nonzero stable summand of a Harris discrete series is infinite-dimensional.
In finite dimension Parseval's identity would give a nonzero constant as the sum of
squared matrix coefficients in `L¹` on the multiplier-one group. -/
theorem harrisSummand_not_finiteDimensional {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter σ P.linearAction χ)
    (hK : ∀ k : K∞, ∀ x ∈ S, P.compactAction k x ∈ S)
    (hL : ∀ X : 𝔤, ∀ x ∈ S, P.lie X x ∈ S)
    {μ : Measure G₁} [μ.IsHaarMeasure]
    (hP : P.IsDiscreteSeries μ) (hS : Nontrivial S) : ¬ FiniteDimensional ℂ S := by
  intro hfin
  let : Module.Finite ℚ A := D.finite_rat
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : LocallyCompactSpace H := (isOpenEmbedding_harrisMultiplierOneInclusion D).locallyCompactSpace
  have : NoncompactSpace H := noncompactSpace_harrisMultiplierOne D C
  let μH := μ.comap (harrisMultiplierOneInclusion D)
  have : μH.IsHaarMeasure := isHaarMeasure_comap_harrisMultiplierOneInclusion D μ
  let W := harrisSummandClosure P S
  let S₀ := S.map P.finitePart.toSubmodule.subtype
  have hW : W = S₀ := S₀.closed_of_finiteDimensional.submodule_topologicalClosure_eq
  have : FiniteDimensional ℂ W := hW.symm ▸ (inferInstance : FiniteDimensional ℂ S₀)
  let R := harrisSummandAction P hP.1 hχ S hK hL
  have hKV (x : W) : Langlands.FiniteVectors.IsFiniteVector
      (harrisSummandCompactAction P hP.1 hχ S hK hL) x := by
    apply (isFiniteVector_harrisSummandAction_iff P hP.1 hχ S hK hL x).mpr
    have hx : (x : P.Space) ∈ S₀ := hW ▸ x.prop
    exact (Submodule.mem_map.mp hx)
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have hs₀ : (s.val : P.Space) ∈ S₀ := Submodule.mem_map.mpr ⟨s, s.prop, rfl⟩
  let x : W := ⟨s.val, hW.symm ▸ hs₀⟩
  have hx : x ≠ 0 := by
    intro he
    exact hs (Subtype.ext (Subtype.ext (congrArg (fun v : W => (v : P.Space)) he)))
  let b := stdOrthonormalBasis ℂ W
  have hLp (i : Fin (Module.finrank ℂ W)) :
      MemLp (fun g : H => inner ℂ (b i) (R g x)) 2 μH :=
    memLp_harrisSummandAction P hP.1 hχ S hK hL hP.2 _ _ (hKV _) (hKV _)
  have hInt : Integrable (fun g : H => ∑ i, ‖inner ℂ (b i) (R g x)‖ ^ 2) μH :=
    integrable_finsetSum Finset.univ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hLp i).aestronglyMeasurable).mp (hLp i)
  have hSum (g : H) : (∑ i, ‖inner ℂ (b i) (R g x)‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [b.sum_sq_norm_inner_right, norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ) x,
      inner_harrisSummandAction]
  simp only [hSum] at hInt
  have hFinite : IsFiniteMeasure μH :=
    (integrable_const_iff_isFiniteMeasure (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).mp hInt
  exact hFinite.measure_univ_lt_top.ne (measure_univ_of_isMulLeftInvariant μH)

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {V : Type a} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation V)

/-- The degree-zero cohomology in the Harris summand calculation vanishes. -/
theorem finrank_harrisPacketSummandCohomology_zero {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter σ P.linearAction χ)
    (hK : ∀ k : K∞, ∀ x ∈ S, P.compactAction k x ∈ S)
    (hL : ∀ X : 𝔤, ∀ x ∈ S, P.lie X x ∈ S)
    {μ : Measure G₁} [μ.IsHaarMeasure]
    (hP : P.IsDiscreteSeries μ)
    (hirr : IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
      (restrictLieAction P.lie S hL)) :
    Module.finrank ℂ ((D.archimedeanPair C).tensorCohomology
      (restrictCompactAction P.compactAction S hK) (restrictLieAction P.lie S hL)
      (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) 0) = 0 := by
  apply (D.archimedeanPair C).finrank_tensorCohomology_zero_of_infiniteDimensional _ _ hirr
  exact harrisSummand_not_finiteDimensional P S hχ hK hL hP hirr.1

end Langlands.Shimura.KottwitzReal
