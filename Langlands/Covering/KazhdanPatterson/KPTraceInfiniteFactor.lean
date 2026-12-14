import Langlands.Covering.KazhdanPatterson.KPTraceTest
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof
import Langlands.Global.AdelicGLInverseTranspose

/-! # The archimedean action of a genuine summand along the KP splitting -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.IsotypicTrace
open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)

local notation "A" => InfiniteAdelicGL K (r+1)
local notation "J" => C.traceInfiniteMap hr h1
local notation "Hpure" => kpPureArchimedeanSubgroup C.datum
local notation "p" => kpNumberFieldAdelicProjection C.datum

/-- The archimedean section lands in the pure archimedean subgroup. -/
def traceInfiniteLift : A →* Hpure :=
  (J).codRestrict (Hpure) fun a => by
    change AdelicGL.finite K (r+1) (p (J a)) = 1
    rw [C.projection_traceInfiniteMap, AdelicGL.finite_ofInfinite]

theorem pure_eq_coefficient_mul (b : Hpure) :
    ∃ (z : rootsOfUnity n K) (a : A), b.val = inl C.datum.cocycle z * J a := by
  let a := AdelicGL.infinite K (r+1) (p b.val)
  have he : p b.val = p (J a) := by
    rw [C.projection_traceInfiniteMap]
    apply AdelicGL.ext_infinite_finite K (r+1)
    · rw [AdelicGL.infinite_ofInfinite]
    · rw [AdelicGL.finite_ofInfinite]
      exact b.property
  have hz := (kpNumberFieldAdelicProjection_eq_one_iff C.datum (b.val * (J a)⁻¹)).mp
    (by rw [map_mul, map_inv, he, mul_inv_cancel])
  exact ⟨_, a, mul_inv_eq_iff_eq_mul.mp hz⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (R : C.datum.cocycle.Extension →* (E →L[ℂ] E))
  (W : Submodule ℂ E) [CompleteSpace W]
  (hW : IsIrreducibleInvariantSubspace (R.comp (kpPureArchimedeanSubgroup C.datum).subtype) W)

local notation "τ" => MonoidHom.comp R J
local notation "π" => MonoidHom.comp R (Hpure).subtype
local notation "ρ" => MonoidHom.comp R C.traceFiniteMap
local notation "hG" => (∀ (z : rootsOfUnity n K) (x : E), R (inl C.datum.cocycle z) x = (C.ε.val z : ℂ) • x)

/-- Restrict the action of the pure archimedean subgroup on its irreducible
subspace along the chosen splitting. -/
def traceFactor : A →* (W →L[ℂ] W) :=
  (restrictAction π W hW.2.2.1).comp (C.traceInfiniteLift hr h1)

local notation "Y" => C.traceFactor hr h1 R W hW

omit [CompleteSpace E] in
theorem traceFactor_irreducible (hg : hG) (hu : IsUnitaryRepresentation τ) :
    IsIrreducibleUnitaryRepresentation Y := by
  refine ⟨⟨?_, ?_⟩, Submodule.nontrivial_iff_ne_bot.mpr hW.1, ?_⟩
  · exact (hu.1.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact fun a x y => hu.2 a x.val y.val
  · intro Q hQ hi
    apply restrictAction_irreducible π W hW.2.2.1 hW.2.2.2 Q hQ
    intro b x hx
    obtain ⟨z, a, ha⟩ := C.pure_eq_coefficient_mul hr h1 b
    have he : restrictAction π W hW.2.2.1 b x = (C.ε.val z : ℂ) • Y a x := by
      apply Subtype.ext
      change R b.val x.val = (C.ε.val z : ℂ) • R (J a) x.val
      rw [ha, map_mul, mul_apply_eq_comp, hg]
    rw [he]
    exact Q.smul_mem _ (hi _ x hx)

variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

theorem traceFactor_integral (hg : hG) (hu : IsUnitaryRepresentation τ)
    (g : SmoothCompactKernel K (r+1)) :
    let L := integratedKernel m τ hu g
    let Z := integratedKernel m Y (C.traceFactor_irreducible hr h1 R W hW hg hu).1 g
    (∀ b, Commute L (ρ b)) ∧ L ∘L W.subtypeL = W.subtypeL ∘L Z ∧ IsTraceClass Z := by
  intro L Z
  have hi := C.traceFactor_irreducible hr h1 R W hW hg hu
  refine ⟨kpIntegratedKernel_commute m τ hu g ρ
    (fun a b => (C.infinite_finite_commute hr h1 a b).map R), ?_, ?_⟩
  · exact (kpIntegratedKernel_intertwine m Y hi.1 g τ hu W.subtypeL (fun _ _ => rfl)).symm
  · obtain ⟨B, hB, htr⟩ := archimedeanUnitaryTraceClass K (r+1) m W (Y) hi g
    have he : Z = B := by
      ext1 x
      exact (integratedKernel_isIntegratedOperator m Y hi.1 g x).trans (hB x).symm
    exact he.symm ▸ htr

include hW in
theorem exists_traceFactor (hg : hG) (hu : IsUnitaryRepresentation τ) :
    ∃ (σ : A →* (W →L[ℂ] W)) (Z : SmoothCompactKernel K (r+1) → (W →L[ℂ] W)),
      IsIrreducibleUnitaryRepresentation (H := W) σ ∧ ∀ g,
      let L := integratedKernel m τ hu g
      IsIntegratedOperator (H := W) m σ g (Z g) ∧ (∀ b, Commute L (ρ b)) ∧
        L ∘L W.subtypeL = W.subtypeL ∘L Z g ∧ IsTraceClass (E := W) (Z g) := by
  have hir := C.traceFactor_irreducible hr h1 R W hW hg hu
  exact ⟨Y, integratedKernel m Y hir.1, hir, fun g =>
    ⟨integratedKernel_isIntegratedOperator m Y hir.1 g,
      C.traceFactor_integral hr h1 R W hW m hg hu g⟩⟩

/-- The infinite factor and all its test integrals for a genuine summand.
The same action works for every smooth compact kernel. -/
theorem summand_infiniteFactor :
    let _top := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
      {X : Submodule ℂ (Lp ℂ 2 ν)} [CompleteSpace X]
      (hX : IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X),
    let R₀ := restrictAction (kpL2RightOperator ν hν) X hX.2.2.2.1
    let hu := kpInfiniteRestriction_unitary hν J (C.continuous_infinite_orbit hr h1 ν hν hfin)
      X hX.2.2.2.1
    ∀ (P : Submodule ℂ X) [CompleteSpace P],
      IsIrreducibleInvariantSubspace (R₀.comp (Hpure).subtype) P →
    ∃ (σ : A →* (P →L[ℂ] P)) (Z : SmoothCompactKernel K (r+1) → (P →L[ℂ] P)),
      IsIrreducibleUnitaryRepresentation (H := P) σ ∧ ∀ g,
      let L := integratedKernel m (R₀.comp J) hu g
      IsIntegratedOperator (H := P) m σ g (Z g) ∧ (∀ b, Commute L (R₀ (C.traceFiniteMap b))) ∧
        L ∘L P.subtypeL = P.subtypeL ∘L Z g ∧ IsTraceClass (E := P) (Z g) := by
  intro top ν hν hfin X hcomplete hX R₀ hu P hP hi
  have hg (z : rootsOfUnity n K) (x : X) :
      R₀ (inl C.datum.cocycle z) x = (C.ε.val z : ℂ) • x :=
    Subtype.ext (hX.1 x.property z)
  exact C.exists_traceFactor hr h1 R₀ P hi m hg hu

end Langlands.KazhdanPatterson.KPTraceCoverData
