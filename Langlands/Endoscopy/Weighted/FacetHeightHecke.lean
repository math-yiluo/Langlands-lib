import Langlands.Endoscopy.Weighted.FacetHeckeFiltration
import Langlands.Endoscopy.Weighted.FacetHeckeLiftHeight
import Langlands.Endoscopy.Weighted.FacetGradeEquiv
import Langlands.Endoscopy.Weighted.FacetMotionBridge
import Langlands.Endoscopy.Weighted.FacetVolumeFactor
import Langlands.Endoscopy.Weighted.FacetInclusionImageProof
import Langlands.Endoscopy.Weighted.FacetKernelRefinementProof

/-! # Comparing translated height laws by the filtrations of the target grades -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v v' c₀ : ToralPoint D ℚ}

namespace Transport

/-- Two families of grade isomorphisms pull back every filtration of the
target grades to the same filtration of the source grades. -/
def SameFiltrations (t : Transport R k) {v v' : ToralPoint D ℚ}
    (τ τ' : ∀ d, t.grade v d ≃+ t.grade v' d) : Prop :=
  ∀ y, t.Position y → ∀ (d s : ℚ) (z : t.grade v d),
    (τ d z).val ∈ t.filtration v' y d s ↔ (τ' d z).val ∈ t.filtration v' y d s

variable {τ τ' : ∀ d, t.grade v d ≃+ t.grade v' d}

theorem SameFiltrations.precomp (h : t.SameFiltrations τ τ')
    {ρ ρ' : ∀ d, t.grade v d ≃+ t.grade v d} (hr : ∀ d z, ρ d z = ρ' d z) :
    t.SameFiltrations (fun d => (ρ d).trans (τ d)) (fun d => (ρ' d).trans (τ' d)) := by
  intro y hy d s z
  simp only [AddEquiv.trans_apply, hr d z]
  exact h y hy d s _

/-- The index data depend on the grade maps only through the pullbacks
of the target filtrations. -/
theorem Indexes.of_sameFiltrations {Z : Residual t v} {n n' n₁ n₂ n₅ : t.iwahoriWeyl v₀}
    {l₄ : ToralPoint D ℚ} (h : t.Indexes v₀ c₀ Z τ n n' n₁ n₂ l₄ n₅)
    (hf : t.SameFiltrations τ τ') : t.Indexes v₀ c₀ Z τ' n n' n₁ n₂ l₄ n₅ := by
  obtain ⟨ha, hb, hc, p₁, p₂, h₁, h₁', h₂, h₂', σ, a, b, c, hs, u, u', hb', he⟩ := h
  refine ⟨ha, hb, hc, p₁, p₂, h₁, h₁', h₂, h₂',
    fun d z => τ' d ((τ d).symm (σ d z)), a, b, c, ?_, u, u', hb', ?_⟩
  · intro y hy d s z
    apply (hs y hy d s z).trans
    simpa only [AddEquiv.apply_symm_apply] using
      hf _ (position_iwahoriWeyl n hy) d s ((τ d).symm (σ d z))
  · intro d z
    simp only [← he d z, AddEquiv.symm_apply_apply]

end Transport

variable [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Preserving the geometric bounds already induces additive equivalences
of the rational grades. -/
theorem Chart.CarriesBounds.exists_gradedTranslation {C : Chart R P} {m : rationalPoints C.G}
    (h : C.CarriesBounds v v' m) (ht : C.Realizes t) (hv : t.Position v) (hv' : t.Position v')
    (f : C.Coordinates) : ∃ τ : ∀ d, t.grade v d ≃+ t.grade v' d, f.GradedTranslation v v' m τ := by
  have hL (d : ℚ) (X : RationalLie.Space C.G) : m • X ∈ f.lattice v' d ↔ X ∈ f.lattice v d := by
    rw [← f.splitBound_iff, extend_smul, ← f.splitBound_iff]
    exact h d _
  obtain ⟨τ, hτ⟩ := Chart.Coordinates.exists_gradeEquiv_of_lattice_iff ht ht hv hv' f f
    (C.rationalAdjointEquiv m) hL
  exact ⟨τ, h, hL, hτ⟩

namespace Inherited.Parabolic

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
  {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
  {Y' : Inherited t S W v₀ e P'} {N : ℕ}

/-- Lift a single motion in the second field, then multiply by a representative
of the residual factor from the index data in the first field. -/
theorem exists_sameFiltrations
    (hI : HeckeIndexStatement.{i,x,y,r,u,w})
    (hL' : IwahoriWeylLiftStatement.{i,x,y,r,u',w})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hv : t.Position v) (hv' : t.Position v')
    (U : Y.At Z) (U' : Y'.At Z) (J : Y.Parabolic T q)
    (b : t.flat e R) {τ : ∀ d, t.grade v d ≃+ t.grade v' d} {m : rationalPoints Y.C.G}
    (hm : Y.f.GradedTranslation v v' m τ) (hb : valuationHeight Y.C.G m = Y.C.eval t e b) :
    ∃ (m' : rationalPoints Y'.C.G) (τ' : ∀ d, t.grade v d ≃+ t.grade v' d),
      Y'.f.GradedTranslation v v' m' τ' ∧ valuationHeight Y'.C.G m' = Y'.C.eval t e b ∧
        t.SameFiltrations τ τ' := by
  obtain ⟨c, n, n', n₁, n₂, n₅, l₄, -, hx, hn⟩ :=
    hI hp hr he h₀ hv hv' U J b τ m hm hb
  obtain ⟨hrv, -, -, p₁, p₂, -, -, -, -, σ, z₂, z', z₁, hs, -, -, -, hz⟩ := hx
  obtain ⟨g, -, hg⟩ := (hL' hp hr he h₀ Y').1 n
  have hg' : Y'.C.CarriesBounds v v' g := by
    intro d X
    refine Iff.trans ?_ ((hg v hv).bounds d X)
    simp only [Chart.splitBound, rootDepth, hrv]
  obtain ⟨ρ, hρ⟩ := hg'.exists_gradedTranslation Y'.realizes hv hv' Y'.f
  obtain ⟨a, ha⟩ := U'.compact.onto (z₂ * z' * z₁)
  refine ⟨g * a.val, _, hρ.mul (U'.gradedTranslation a), ?_, ?_⟩
  · rw [U'.valuationHeight_mul_val, hg.valuationHeight_eq_flatHeight Y'.realizes he h₀ hv, hn]
  · intro y hy d s z
    have hy' : t.Position (n.val.symm y) := Transport.position_iwahoriWeyl n⁻¹ hy
    have hs' := hρ.sends U'.compact.range_eq hg
    have h := (hs _ hy' d s (U'.gradeMap a d z)).symm.trans (hs' _ hy' d s (U'.gradeMap a d z))
    rw [Equiv.apply_symm_apply] at h
    simp only [AddEquiv.trans_apply, hz, At.gradeMap_apply, ha] at h ⊢
    exact h

/-- Apply the single-field formula twice with the same indices. -/
theorem fibreLaw_eq_of_sameFiltrations
    (hF : HeckeFormulaStatement.{i,x,y,r,u,w}) (hF' : HeckeFormulaStatement.{i,x,y,r,u',w})
    (hI : HeckeIndexStatement.{i,x,y,r,u,w})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hv : t.Position v) (hv' : t.Position v')
    (U : Y.At Z) (U' : Y'.At Z) (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
    (b : t.flat e R) {τ τ' : ∀ d, t.grade v d ≃+ t.grade v' d}
    {m : rationalPoints Y.C.G} {m' : rationalPoints Y'.C.G}
    (hm : Y.f.GradedTranslation v v' m τ) (hm' : Y'.f.GradedTranslation v v' m' τ')
    (hb : valuationHeight Y.C.G m = Y.C.eval t e b)
    (hb' : valuationHeight Y'.C.G m' = Y'.C.eval t e b)
    (hf : t.SameFiltrations τ τ') (H : t.flat e T) :
    J.fibreLaw U.gradeKernel m H = J'.fibreLaw U'.gradeKernel m' H := by
  obtain ⟨c, n, n', n₁, n₂, n₅, l₄, hc, hx, hn⟩ :=
    hI hp hr he h₀ hv hv' U J b τ m hm hb
  rw [hF hp hr he h₀ hv hv' U J b τ m hm hb hc n n' n₁ n₂ n₅ l₄ hx hn H,
    hF' hp hr he h₀ hv hv' U' J' b τ' m' hm' hb' hc n n' n₁ n₂ n₅ l₄
      (hx.of_sameFiltrations hf) hn H]

/-- The translated law follows by averaging over the matched permutations
of the source grades. Only the second field needs to lift the motion. -/
theorem mass_eq_of_hecke
    (hF : HeckeFormulaStatement.{i,x,y,r,u,w}) (hF' : HeckeFormulaStatement.{i,x,y,r,u',w})
    (hI : HeckeIndexStatement.{i,x,y,r,u,w}) (hL' : IwahoriWeylLiftStatement.{i,x,y,r,u',w})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hv : t.Position v)
    (U : Y.At Z) (U' : Y'.At Z) (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
    (v' : ToralPoint D ℚ) (b : t.flat e R) (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G)
    (hv' : t.Position v') (hn : Y.C.CarriesBounds v v' n) (hn' : Y'.C.CarriesBounds v v' n')
    (hb : valuationHeight Y.C.G n = Y.C.eval t e b)
    (hb' : valuationHeight Y'.C.G n' = Y'.C.eval t e b)
    (H : t.flat e T) : J.mass U n H = J'.mass U' n' H := by
  obtain ⟨τ, hτ⟩ := hn.exists_gradedTranslation Y.realizes hv hv' Y.f
  obtain ⟨m', τ', hm', ha', hf⟩ :=
    exists_sameFiltrations hI hL' hp hr he h₀ hv hv' U U' J b hτ hb
  have hcos := (U'.coset_iff hn' m').mpr ⟨hm'.bounds, ha'.trans hb'.symm⟩
  refine Eq.trans (b := J'.mass U' m' H) ?_ ?_
  · have h := joint_eq_of_fibreLaw U U' J J' U.gradePerm U'.gradePerm
      U.locallyConstant_gradePerm U'.locallyConstant_gradePerm
      (U.range_gradePerm.trans U'.range_gradePerm.symm) n m' H
      (fun g g' hg => fibreLaw_eq_of_sameFiltrations hF hF' hI hp hr he h₀ hv hv' U U' J J' b
        (hτ.mul (U.gradedTranslation g)) (hm'.mul (U'.gradedTranslation g'))
        ((U.valuationHeight_mul_val n g).trans hb) ((U'.valuationHeight_mul_val m' g').trans ha')
        (hf.precomp (fun d z => by rw [At.gradeMap_eq_gradePerm, At.gradeMap_eq_gradePerm, hg])) H)
      (1 : _ →* Equiv.Perm Unit) 1
    simpa only [LocalParabolic.jointHeightMass, MonoidHom.comp_apply, MonoidHom.one_apply,
      and_true, exists_prop, mass, LocalParabolic.heightMass] using h
  · simpa only [mass, mul_inv_cancel_left] using
      J'.Q.heightMass_mul_of_mem U'.compact.K n' hcos (J'.L.eval t e H)

end Inherited.Parabolic

open Inherited

/-- Reduction to the single-field Hecke formula in both fields, the index
construction in the first and the lift of motions in the second. -/
theorem heightLaw_of_hecke
    (hF : HeckeFormulaStatement.{i,x,y,r,u,w}) (hF' : HeckeFormulaStatement.{i,x,y,r,u',w})
    (hI : HeckeIndexStatement.{i,x,y,r,u,w}) (hL' : IwahoriWeylLiftStatement.{i,x,y,r,u',w}) :
    HeightLawStatement.{i,x,y,r,u,u',w} := by
  have hO : OuterMassStatement.{i,x,y,r,u,u',w} :=
    outerMass_of_inputs kernelRefinement kernelRefinement
      (fibreLawStatement_iff.mpr (fibreLaw_translation_of_hecke hF hF' hI)) inclusionImage
  intro D I R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v d N
    hp hr he h₀ hv _ Y Y' Z U U'
  refine ⟨U.volume_eq U' hp hr h₀ hv, fun J J' => ?_⟩
  refine ⟨?_, ?_, Parabolic.mass_eq_of_hecke hF hF' hI hL' hp hr he h₀ hv U U' J J'⟩
  · intro H σ
    rw [← J.outerMass_refl, ← J'.outerMass_refl]
    exact hO hp hr he h₀ hv he h₀ hv U U' (At.Inclusion.refl U) (At.Inclusion.refl U') J J' H σ
  · intro R₀ t₀ Y₀ Y₀' Z₀ U₀ U₀' j j' he₁ h₁ hv₁ _
    exact hO (d := d) hp hr he h₀ hv he₁ h₁ hv₁ U U' j j' J J'

end Langlands.Endoscopy.Weighted.Facet
