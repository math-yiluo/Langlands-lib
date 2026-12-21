import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDiagonal
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeyl

/-! # The two components of an absolutely convergent Weyl integral -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive MeasureTheory

universe u v b
variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (c : Component H G)

/-- The radical and its actual image in the ambient group. -/
def onRadical (N : Subgroup H) : N ≃ₜ* N.map c.inc where
  toMulEquiv := N.equivMapOfInjective c.inc c.embedding.injective
  continuous_toFun := (c.embedding.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply c.embedding.isEmbedding.continuous_iff.mpr
    exact continuous_subtype_val.congr fun n => congrArg Subtype.val
      ((N.equivMapOfInjective c.inc c.embedding.injective).apply_symm_apply n).symm

/-- Map the target radical by inclusion. The hypothesis compares the two
moved source radicals on the subgroup. -/
def onDomain {M N K : Subgroup H} {w : H} {a : G}
    (h : ∀ x, x ∈ movedRadical M w ↔ c.inc x ∈ movedRadical (K.map c.inc) a) :
    WeylQuotient M N w ≃ₜ WeylQuotient (K.map c.inc) (N.map c.inc) a :=
  Homeomorph.Quotient.congr (c.onRadical N).toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change (y : H) * (x : H)⁻¹ ∈ movedRadical M w ↔
      c.inc y * (c.inc x)⁻¹ ∈ movedRadical (K.map c.inc) a
    rw [h, map_mul, map_inv])

/-- Absolute convergence and value on the actual ambient left quotient. -/
def IntegralAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M N : Subgroup G) (a : G) [MeasurableSpace (WeylQuotient M N a)]
    (μ : Measure (WeylQuotient M N a)) (F : G → E) (g : G) (y : E) : Prop :=
  ∃ k : WeylQuotient M N a → E, (∀ n : N, k (Quotient.mk _ n) = F (g * (n : G)⁻¹ * a)) ∧
    Integrable k μ ∧ (∫ x, k x ∂μ) = y

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {R : RealReductiveGroup 𝔸 H} {P Q S : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {D : Option (σ.Space →L[ℂ] σ.Space)}

/-- The quotient homeomorphism for a representative in the subgroup. -/
def domainInc (w : WeylLift P Q) : w.domain ≃ₜ
    WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep) :=
  c.onDomain (by
    intro x
    change w.rep⁻¹ * x * (w.rep⁻¹)⁻¹ ∈ radical P ↔
      (c.inc w.rep)⁻¹ * c.inc x * ((c.inc w.rep)⁻¹)⁻¹ ∈ (radical P).map c.inc
    simp only [← map_inv, ← map_mul, Subgroup.mem_map_iff_mem c.embedding.injective])

variable {c} (e : c.Outer P S)

/-- For a determinant-minus-one representative, the subgroup source
parabolic is the image of the original source by the reflection. -/
def domainOuter (e : c.Outer P S) (w : WeylLift S Q) : w.domain ≃ₜ
    WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε) :=
  c.onDomain (by
    intro x
    change w.rep⁻¹ * x * (w.rep⁻¹)⁻¹ ∈ radical S ↔
      (c.inc w.rep * c.ε)⁻¹ * c.inc x * ((c.inc w.rep * c.ε)⁻¹)⁻¹ ∈ (radical P).map c.inc
    rw [e.radical, ← Subgroup.mem_map_iff_mem c.embedding.injective, c.conj]
    simp only [map_mul, map_inv, inv_inv, mul_inv_rev, inv_ε, mul_assoc])

omit [IsTopologicalGroup H] [IsTopologicalGroup G] in
private theorem integralAt_map {M N K : Subgroup H} {w : H} {a : G}
    (h : ∀ x, x ∈ movedRadical M w ↔ c.inc x ∈ movedRadical (K.map c.inc) a)
    [MeasurableSpace (WeylQuotient M N w)] [BorelSpace (WeylQuotient M N w)]
    [MeasurableSpace (WeylQuotient (K.map c.inc) (N.map c.inc) a)]
    [BorelSpace (WeylQuotient (K.map c.inc) (N.map c.inc) a)]
    {μ : Measure (WeylQuotient M N w)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : G → E} {g : G} {y : E} (f : WeylQuotient M N w → E)
    (hf : ∀ n : N, f (Quotient.mk _ n) = F (g * (c.inc n)⁻¹ * a))
    (hi : Integrable f μ) (hy : (∫ x, f x ∂μ) = y) :
    IntegralAt (K.map c.inc) (N.map c.inc) a (μ.map (c.onDomain h)) F g y := by
  let d := (c.onDomain (N := N) h).toMeasurableEquiv
  refine ⟨f ∘ d.symm, ?_, (integrable_map_equiv d _).mpr ?_, ?_⟩
  · intro n
    obtain ⟨m, rfl⟩ := (c.onRadical N).surjective n
    change f (d.symm (d (Quotient.mk _ m))) = _
    rw [d.symm_apply_apply]
    exact hf m
  · simpa only [Function.comp_def, d.symm_apply_apply] using hi
  · change (∫ x, (f ∘ d.symm) x ∂μ.map d) = y
    rw [integral_map_equiv]
    simpa only [Function.comp_apply, d.symm_apply_apply] using hy

variable {w : WeylLift P Q} {D' : Option (σ.Space →L[ℂ] σ.Space)}

omit [IsTopologicalGroup G] in
/-- On either component the same quotient measure gives the full integral. -/
theorem integral_lift [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep))]
    [BorelSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep))]
    {μ : Measure w.domain} {T : w.Operator σ ν} (hT : w.Realizes μ T)
    (h : c.Compatible D D' T.toLinearMap) (F : c.induced P σ ν D) (g : G) :
    IntegralAt ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep)
      (μ.map (c.domainInc w)) F.val g ((lift T h F).val g) := by
  obtain ⟨b, x, rfl⟩ := c.exists_chart g
  have ht := hT (c.res _ D b F) x
  refine integralAt_map _ (w.kernel (c.res _ D b F) x) ?_ ht.1 (ht.2.trans ?_)
  · intro n
    rw [WeylLift.kernel_mk, res_apply, chart_mul, chart_mul, map_inv]
  · exact congrArg (fun f => f.val x) (res_lift T h F b).symm

/-- In inverted coordinates the reflected lift has representative `i(w) ε`. -/
theorem integral_liftOuter {a : WeylLift S Q} [MeasurableSpace a.domain] [BorelSpace a.domain]
    [MeasurableSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc a.rep * c.ε))]
    [BorelSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc a.rep * c.ε))]
    {μ : Measure a.domain} {T : a.Operator (e.act σ) (e.parameter ν)} (hT : a.Realizes μ T)
    (h : c.Compatible D D' T.toLinearMap) (F : c.induced P σ ν D) (g : G) :
    IntegralAt ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc a.rep * c.ε)
      (μ.map (domainOuter e a)) F.val g ((liftOuter e T h F).val g) := by
  obtain ⟨b, x, rfl⟩ := c.exists_chart g
  have ht := hT (c.res _ D b (e.left σ ν D F)) x
  refine integralAt_map (E := σ.Space) _
    (a.kernel (σ := e.act σ) (ν := e.parameter ν) (c.res _ D b (e.left σ ν D F)) x)
    ?_ ht.1 ?_
  · intro n
    rw [WeylLift.kernel_mk, res_apply, Outer.left_apply, chart_mul, chart_mul, map_inv, mul_assoc _ _ c.ε]
  · exact ht.2.trans (congrArg (fun f => f.val x) (res_lift T h (e.left σ ν D F) b).symm)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
