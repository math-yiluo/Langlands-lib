import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitModulus
import Langlands.Representation.RealReductive.ParabolicSubgroups

/-! # The pinned split Jacquet cell and Weyl quotient measure -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) (ψ : UnitaryAdditiveCharacter F)

theorem symm_mul (n m : P.nilradicalSubgroup) :
    p.coord.symm (n * m) = p.coord.symm n + p.coord.symm m := by
  apply p.coord.injective
  rw [p.add, p.coord.apply_symm_apply, p.coord.apply_symm_apply, p.coord.apply_symm_apply]

theorem symm_one : p.coord.symm 1 = 0 := by
  simpa using (p.symm_mul 1 1).symm

/-- The character transported along the upper root coordinate. -/
def character : P.nilradicalSubgroup →* ℂˣ where
  toFun n := Units.mk0 (ψ.complex (p.coord.symm n))
    (norm_ne_zero_iff.mp (by rw [ψ.norm_complex]; exact one_ne_zero))
  map_one' := by
    apply Units.ext
    change ψ.complex (p.coord.symm 1) = 1
    rw [p.symm_one, AddChar.map_zero_eq_one]
  map_mul' n m := by
    apply Units.ext
    change ψ.complex (p.coord.symm (n * m)) = ψ.complex (p.coord.symm n) * ψ.complex (p.coord.symm m)
    rw [p.symm_mul, AddChar.map_add_eq_mul]

theorem character_coord (x : F) : (p.character ψ (p.coord x) : ℂ) = ψ.complex x :=
  congrArg ψ.complex (p.coord.symm_apply_apply x)

theorem continuous_character : Continuous (fun n => (p.character ψ n : ℂ)) :=
  ψ.continuous_complex.comp p.coord.symm.continuous

theorem norm_character (n : P.nilradicalSubgroup) : ‖(p.character ψ n : ℂ)‖ = 1 :=
  ψ.norm_complex _

theorem nontrivial_character : ∃ n, p.character ψ n ≠ 1 := by
  by_contra! h
  apply ψ.nontrivial
  ext x
  change ψ.complex x = 1
  rw [← p.character_coord ψ x, h, Units.val_one]

variable [MeasurableSpace F] [BorelSpace F] (μ : AdditiveHaarMeasure F)

section Cell

variable [MeasurableSpace G] [BorelSpace G]

/-- The domain is the upper root itself and the opposite subgroup is its conjugate
by the inverse lift. -/
def cell : JacquetCell P.nilradicalSubgroup where
  opp := P.nilradicalSubgroup.comap (MulAut.conj (ι sl2Weyl)).toMonoidHom
  long := ι sl2Weyl
  domain := P.nilradicalSubgroup
  mem_domain n := by
    change n ∈ P.nilradicalSubgroup ↔ ι sl2Weyl * ((ι sl2Weyl)⁻¹ * n * ι sl2Weyl) *
      (ι sl2Weyl)⁻¹ ∈ P.nilradicalSubgroup
    simp [mul_assoc]
  le := le_rfl
  μ := p.measure μ
  haar := p.haar μ

def splitCell : SplitCell ι ψ μ (p.cell μ) (p.character ψ) where
  coord := p.coord
  measure := ⟨p.coord.measurable, rfl⟩
  argument x := by
    change (p.coord x : G)⁻¹ * ι sl2Weyl = _
    rw [p.coe_coord, SL2.chart, map_mul, map_inv, mul_inv_rev, inv_inv]
  character x := by
    change (p.character ψ (p.coord x) : ℂ)⁻¹ = _
    rw [p.character_coord, AddChar.map_neg_eq_inv]

end Cell

variable (w : WeylLift Q P)

/-- Project the upper root to the integration quotient of the smooth operator. -/
def quotient (x : F) : w.domain :=
  Quotient.mk _ (⟨ι (sl2Upper x), by rw [radical, P.coverN_id]; exact p.unipotent x⟩ : radical P)

omit [MeasurableSpace F] [BorelSpace F] in
theorem continuous_quotient : Continuous (p.quotient w) :=
  continuous_quotient_mk'.comp ((ι.continuous.comp SL2.continuous_sl2Upper).subtype_mk _)

variable [MeasurableSpace w.domain]

def quotientMeasure : Measure w.domain := μ.measure.map (p.quotient w)

theorem splitRoot [BorelSpace w.domain] (hw : ι sl2Weyl = w.rep) :
    SplitRoot ι w μ (p.quotientMeasure μ w) where
  lift := hw
  root x := by rw [radical, P.coverN_id]; exact p.unipotent x
  measure := ⟨(p.continuous_quotient w).measurable, rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {p ψ μ}

/-- The split coefficient with all three measures determined by one root coordinate. -/
theorem coefficient {w : WeylLift P P} [MeasurableSpace w.domain] [BorelSpace w.domain]
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    {ℓ : σ.Space →L[ℂ] ℂ} {J : w.Operator σ ν}
    {Ω : ∀ x, Whittaker.functionals P.nilradicalSubgroup (p.character ψ) (Ind P σ x)}
    {Ω' : ∀ x, Whittaker.functionals P.nilradicalSubgroup (p.character ψ) (Ind P (w.act σ) x)}
    (hw : ι sl2Weyl = w.rep) (hJ : w.Realizes (p.quotientMeasure μ w) J)
    (h : EntireJacquet (p.cell μ) (p.character ψ) σ ℓ.toLinearMap Ω)
    (h' : EntireJacquet (p.cell μ) (p.character ψ) (w.act σ) ℓ.toLinearMap Ω')
    {m : ℕ} {η : Fˣ → ℂˣ} {s v₀ γ : ℂ} (b : SplitCompact ι σ ℓ η)
    (hr : SplitRadial η m v₀) (hm : Module.finrank ℝ F = m)
    (hν : ν p.H = (m : ℂ) * (s + v₀)) (hc : SplitFormula ψ μ m η s γ)
    (f : P.normalizedInductionSmooth σ ν) :
    γ * (Ω' (w.parameter ν)).val (J f) = (Ω ν).val f :=
  (p.splitRoot μ w hw).coefficient hJ (p.splitCell ψ μ) (p.splitCell ψ μ)
    p.direction p.direction h h' (p.weight μ b hr hm hν) hc f

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
