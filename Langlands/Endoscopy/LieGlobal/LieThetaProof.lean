import Langlands.Endoscopy.LieGlobal.LieTheta
import Langlands.Endoscopy.LieGlobal.PoissonProof
import Langlands.Endoscopy.LieGlobal.ChamberMajorantProof
import Langlands.Global.AdelicGLTopology
import Langlands.Global.InfinitePlaceMatrixRealization

/-! # Descent and continuity by rational conjugation and compact domination -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme Global.RankinSelbergGlobal
  Global.RankinSelbergGlobal.EqualAnalytic Automorphic.CuspidalWhittaker

universe u

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  {n : ℕ}

private theorem compact_domination {Ψ : RowVector k n → ℂ} (hΨ : IsRowDominated k n Ψ)
    {Q : Set (AdelicGL k n)} (hQ : IsCompact Q) :
    ∃ b : RatRow k n → ℝ, Summable b ∧
      ∀ C, ∀ q ∈ Q, ‖Ψ (ratRow k n C * q.val)‖ ≤ b C := by
  obtain ⟨b, hb, _, h⟩ := chamberMajorant hΨ hQ 1 zero_le_one 0
  refine ⟨b, hb, fun C q hq => ?_⟩
  have h' := h 0 q hq C (fun _ i hi => ⟨i, hi, by simp⟩)
  simpa only [chamberRow, torInf_zero, map_one, one_mul] using h'

private theorem row_sum_continuous {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (φ : ℂ → E) (hc : Continuous φ) (he : ∀ z, ‖φ z‖ = ‖z‖)
    {Ψ : RowVector k n → ℂ} (hΨ : IsRowDominated k n Ψ) (hcont : Continuous Ψ) :
    Continuous fun q : AdelicGL k n => ∑' C, φ (Ψ (ratRow k n C * q.val)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨Q, hQ, hq⟩ := exists_compact_mem_nhds q
  obtain ⟨b, hb, h⟩ := compact_domination hΨ hQ
  have hsum := continuousOn_tsum
    (f := fun C (p : AdelicGL k n) => φ (Ψ (ratRow k n C * p.val))) (s := Q)
    (fun C => (hc.comp (continuous_rowMul_term k n hcont C)).continuousOn)
    hb (fun C p hp => (he _).le.trans (h C p hp))
  exact hsum.continuousAt hq

/-- The row realization of the adjoint action depends continuously on the point. -/
theorem continuous_adjointRowMatrix (c : Lie.FiniteCoordinates G n) :
    Continuous (adjointRowMatrix c) :=
  (GeneralLinear.continuous_inverseTranspose n (Adeles k)).comp
    ((Lie.adjointRepresentation c).continuous_affineMatrix (.of k (Adeles k))).inv

private def ratConjugation (a : RationalGroupPoints k G) :
    Additive (lieKernel G k) ≃ Additive (lieKernel G k) where
  toFun := adjoint G k a
  invFun := adjoint G k a⁻¹
  left_inv X := by
    change (adjoint G k a⁻¹ * adjoint G k a) X = X
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  right_inv X := by
    change (adjoint G k a * adjoint G k a⁻¹) X = X
    rw [← map_mul, mul_inv_cancel, map_one]; rfl

variable {f : Additive (lieKernel G (Adeles k)) → ℂ}

private theorem tsum_independent {E : Type} [NormedAddCommGroup E] (φ : ℂ → E)
    {g h : normOneSubgroup k G}
    (hgh : LeftCosetSpace.mk (rationalNormOneSubgroup k G) g =
      LeftCosetSpace.mk (rationalNormOneSubgroup k G) h) :
    ∑' X, φ (conjugateValue g.val⁻¹ f X) = ∑' X, φ (conjugateValue h.val⁻¹ f X) := by
  obtain ⟨a, ha⟩ := (LeftCosetSpace.mk_eq_mk_iff _ g h).mp hgh
  have hh : h = rationalNormOne k G a * g := by rw [ha, inv_mul_cancel_right]
  rw [hh, Subgroup.coe_mul, rationalNormOne_val, mul_inv_rev, ← map_inv,
    ← (ratConjugation a⁻¹).tsum_eq (fun X => φ (conjugateValue g.val⁻¹ f X))]
  apply tsum_congr
  intro X
  change φ (f (adjoint G (Adeles k) g.val⁻¹
    (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) (adjoint G k a⁻¹ X)))) = _
  rw [adjoint_naturality, conjugateValue, map_mul]
  rfl

private theorem continuous_quotient_sum {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (φ : ℂ → E) (hc : Continuous φ) (he : ∀ z, ‖φ z‖ = ‖z‖)
    (c : Lie.FiniteCoordinates G n) (hf : IsLieSchwartz c f) :
    Continuous (fun z : NormOneRationalQuotient k G =>
      ∑' X, φ (conjugateValue z.out.val⁻¹ f X)) := by
  let : CompactSpace (AdeleQuotient k) := compactSpace_adeleQuotient k
  let Ψ := fun y => f ((lieRow c (.of k (Adeles k))).symm y)
  obtain ⟨hcont, _, hdom⟩ := schwartzBruhat_properties k n (Φ := Ψ) hf
  apply (LeftCosetSpace.continuous_iff (rationalNormOneSubgroup k G)).mpr
  have had : Continuous fun g : normOneSubgroup k G => adjointRowMatrix c g.val⁻¹ :=
    (continuous_adjointRowMatrix c).comp continuous_subtype_val.inv
  apply ((row_sum_continuous φ hc he hdom hcont).comp had).congr
  intro g
  refine Eq.trans ?_ (tsum_independent (f := f) φ (g := g)
    (h := (LeftCosetSpace.mk (rationalNormOneSubgroup k G) g).out)
    (Quotient.out_eq _).symm)
  change ∑' C, φ (Ψ (ratRow k n C * (adjointRowMatrix c g.val⁻¹).val)) = _
  rw [← (lieRow c (.of k k)).tsum_eq]
  apply tsum_congr
  intro X
  rw [← lieRow_adjoint]
  simp only [Ψ, Equiv.symm_apply_apply, conjugateValue]

/-- Both functions descend and the series converge for every representative. -/
theorem lieThetaDescent : LieThetaDescentStatement.{u} := by
  intro k _ _ G _ _ n c f hf
  refine ⟨continuous_quotient_sum id continuous_id (fun _ => rfl) c hf,
    continuous_quotient_sum norm continuous_norm (fun _ => norm_norm _) c hf, ?_⟩
  intro g z
  have hz : LeftCosetSpace.mk (rationalNormOneSubgroup k G) g =
      LeftCosetSpace.mk (rationalNormOneSubgroup k G) z.out := (Quotient.out_eq z).symm
  let : CompactSpace (AdeleQuotient k) := compactSpace_adeleQuotient k
  let Ψ := fun y => f ((lieRow c (.of k (Adeles k))).symm y)
  have hdom := (schwartzBruhat_properties k n (Φ := Ψ) hf).2.2
  obtain ⟨b, hb, h⟩ := compact_domination hdom
    (isCompact_singleton (x := adjointRowMatrix c g.val⁻¹))
  have hs : Summable (conjugateValue g.val⁻¹ f) := by
    apply Summable.of_norm_bounded (hb.comp_injective (lieRow c (.of k k)).injective)
    intro X
    have h' := h (lieRow c (.of k k) X) _ (Set.mem_singleton _)
    rw [← lieRow_adjoint] at h'
    simpa only [Ψ, Equiv.symm_apply_apply, conjugateValue, Function.comp_apply] using h'
  have he : ∑' X, conjugateValue g.val⁻¹ f X = lieTheta f z :=
    tsum_independent (f := f) id hz
  have he' : ∑' X, ‖conjugateValue g.val⁻¹ f X‖ = lieThetaAbs f z :=
    tsum_independent (f := f) norm hz
  rw [← he, ← he']
  exact ⟨hs.hasSum, hs.norm.hasSum⟩

end Langlands.Endoscopy.LieGlobal
