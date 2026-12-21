import Langlands.Endoscopy.CoTempered.RationalCasselman
import Langlands.Endoscopy.CoTempered.RationalTransportProof
import Langlands.Endoscopy.CoTempered.DetTwistScalarProof
import Langlands.Representation.Exponents.TemperedSubquotientScalarProof
import Langlands.Representation.Exponents.CasselmanConeNormBounds

/-! # Evaluating a tempered Jacquet exponent on the classical scalar cocharacter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.CoTempered

open GroupScheme Plancherel Aubert.General Aubert.General.RepresentedParabolic

universe u v w

variable {F E G : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [tE : TopologicalSpace E] [Algebra F E]
  [Group G] [TopologicalSpace G] {P : Subgroup G}
  {L : ClassicalLevi E P} {D : RationalRealization F G}

local instance : T2Space F := BruhatTits.localField_t2Space F

set_option maxHeartbeats 1200000 in
/-- A scalar action on the contracting cocharacter with modulus `|x|_F ^ b` on
an element of valuation one determines the value `b` of a genuine Jacquet exponent.
For a tempered representation this value is nonnegative. -/
theorem ClassicalLevi.RationalData.exists_exponent_of_scalar (R : L.RationalData D)
    {π : SmoothRep.{0,u,v} ℂ G} (hπ : IsNormalizedExponentTempered D.chart.reductive (D.rep π))
    {W : Type w} [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (σ : Representation ℂ (pointImage (R.l ≫ R.p)) W)
    (S : Subrepresentation ((jacquetFunctor R.p R.l R.r R.hp R.hr R.hl R.hmul).obj
      (D.rep π)).representation)
    (f : S.toRepresentation.IntertwiningMap σ) (hf : Function.Surjective f)
    (x : Fˣ) (hx : (fieldOrderUnits F x).toAdd = 1) (b : ℝ) (z : ℂ)
    (hz : ‖z‖ = LocalField.residueNormalizedAbsoluteValue F x ^ b)
    (hact : ∀ w, σ (splitComponentPointsMap (R.l ≫ R.p) R.a
      (CocharacterUniformizer.cocharacterPoints F R.A R.c x)) w = z • w) :
    ∃ χ : rationalPoints R.A.toGrp →* ℂˣ,
      IsNormalizedJacquetExponent R.p R.l R.r R.hp R.hl R.hr R.hmul R.ha (D.rep π) χ ∧
      ParabolicRootPresentation.cocharacterEvaluation R.c
        (SplitTorus.normalizedRealPart R.ha.isCentralSplitTorus.1.1 χ) = b ∧ 0 ≤ b := by
  have := D.chart.reductive.smooth
  obtain ⟨χ, he, _, hcone, hscalar⟩ := temperedSubquotientScalar F D.chart.G D.chart.reductive
    R.Q R.M R.U R.A R.p R.l R.r R.a R.hp R.hl R.hr R.hmul R.ha (D.rep π) hπ W σ S f hf
  refine ⟨χ, he, ?_⟩
  let hA := R.ha.isCentralSplitTorus.1.1
  let t := CocharacterUniformizer.cocharacterPoints F R.A R.c x
  have heval : ParabolicRootPresentation.cocharacterEvaluation R.c
      (SplitTorus.normalizedRealPart hA χ) = b := by
    have := R.ha.isAffine
    have hnorm : ‖(χ t : ℂ)‖ = LocalField.residueNormalizedAbsoluteValue F x ^ b := by
      rw [hscalar t z hact, hz]
    have hx' := fieldNormUnits_rpow F x
    rw [hx, Int.cast_one, fieldNormUnits_val] at hx'
    have hq : 1 < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    have hq0 : 0 < (LocalField.residueCardinality F : ℝ) := zero_lt_one.trans hq
    rw [SplitTorus.norm_eq_rpow_normalizedRealPart hA χ he.1 t,
      SplitTorus.valuation_cocharacterPoints_of_order_one hA x hx R.c,
      ← hx', ← Real.rpow_mul hq0.le, neg_one_mul, Real.rpow_right_inj hq0 hq.ne',
      neg_inj] at hnorm
    exact hnorm
  refine ⟨heval, ?_⟩
  obtain ⟨pres⟩ := hπ.nonempty_presentation R.p R.l R.a R.hp R.hl R.ha
  rw [← heval]
  exact RootCombination.linearMap_nonneg_of_mem_nonneg pres.finite_restrictedRoots
    (ParabolicRootPresentation.cocharacterEvaluation R.c)
    (fun _ hβ => (pres.cocharacterEvaluation_pos_of_mem_restrictedRoots
      R.hr R.c R.orientation hβ).le) (hcone pres)

variable [FiniteDimensional F E] [IsModuleTopology F E]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

set_option maxHeartbeats 1200000 in
/-- The scalar direction of a twisted constituent evaluates a normalized Jacquet
exponent at `[E:F] k s`. Here `k` is the size of the general linear block. -/
theorem ClassicalLevi.RationalData.exists_exponent_of_occursTwist (R : L.RationalData D)
    {T : LocalFieldData E} (hT : T.topology = tE)
    {π : SmoothRep.{0,u,v} ℂ G} (hπ : IsNormalizedExponentTempered D.chart.reductive (D.rep π))
    {s : ℝ} (ho : L.OccursTwist T π (fun _ => True) s) :
    ∃ χ : rationalPoints R.A.toGrp →* ℂˣ,
      IsNormalizedJacquetExponent R.p R.l R.r R.hp R.hl R.hr R.hmul R.ha (D.rep π) χ ∧
      ParabolicRootPresentation.cocharacterEvaluation R.c
        (SplitTorus.normalizedRealPart R.ha.isCentralSplitTorus.1.1 χ) =
        (Module.finrank F E : ℝ) * L.k * s ∧ 0 ≤ s := by
  obtain ⟨ρ, ρ₀, τ, hi, hsc, hu, _, htw, hocc⟩ := ho
  obtain ⟨hirr, S, f, hf⟩ := (R.occurs_point_iff π ρ τ).mp hocc
  let σ : Representation ℂ (pointImage (R.l ≫ R.p)) _ :=
    (L.tensorAction ρ τ).comp R.pointEquiv.toMonoidHom
  have : σ.IsIrreducible := hirr
  have : Nontrivial (↑ρ.obj ⊗[ℂ] ↑τ.obj) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (pointImage (R.l ≫ R.p))) σ.asModule
  obtain ⟨x, hx⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  obtain ⟨z, hact, hz⟩ := detTwistScalar L T hT ρ ρ₀ τ s hi hsc hu htw x _ (R.scalar x)
  obtain ⟨χ, he, hval, hnonneg⟩ := R.exists_exponent_of_scalar hπ σ S f hf x
    (congrArg Multiplicative.toAdd hx) _ z hz hact
  exact ⟨χ, he, hval, nonneg_of_mul_nonneg_right hnonneg
    (mul_pos (by exact_mod_cast (Module.finrank_pos (R := F) (M := E)))
      (by exact_mod_cast L.pos))⟩

/-- The Casselman input of the first witness follows from rational temperedness. -/
theorem rationalCasselman : RationalCasselmanStatement.{u,v} := by
  intro F E G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C D T hT σ hσ s ho
  obtain ⟨P, hP, hocc⟩ := ho
  obtain ⟨_, _, _, hs⟩ := (D.data P hP).exists_exponent_of_occursTwist hT hσ hocc
  exact hs

end Langlands.Endoscopy.CoTempered
