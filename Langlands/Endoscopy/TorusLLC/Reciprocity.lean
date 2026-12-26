import Langlands.Endoscopy.TorusLLC.Basic
import Langlands.Endoscopy.MW.Triplet
import Langlands.ClassFieldTheory.Local.Artin.FiniteArtin
import Langlands.LocalField.FiniteExtension

/-! # Reciprocity conventions for the local Weil groups of the triplets -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry Weil.Archimedean

universe u v

section General

variable {F : Type u} [Field F] [TopologicalSpace F] {W : Type v} [Group W] [TopologicalSpace W]
  [IsTopologicalGroup W] (q : W →ₜ* Gal(AlgebraicClosure F/F))

/-- Reciprocity data are abelianization maps: every `r_E` is continuous for the module
topology of `E` over `F`, surjective, and its kernel is the closure of the commutator
subgroup of `W_E`. -/
def IsWeilReciprocity (r : Reciprocity q) : Prop :=
  ∀ (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E],
    letI : TopologicalSpace E := moduleTopology F E
    Continuous (r E) ∧ Function.Surjective (r E) ∧
      (r E).ker = (commutator (weilSubgroup q E)).topologicalClosure

end General

section Nonarchimedean

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The projection of the local Weil group of the triplets, on the algebraic closure. -/
abbrev nonarchProjection : Weil.Local.SepClosed.localWeilGroup F (AlgebraicClosure F) →ₜ*
    Gal(AlgebraicClosure F/F) :=
  Weil.Local.SepClosed.localProjection F (AlgebraicClosure F)

/-- The geometric normalization at a finite subextension `E`, with its spectral
local-field structure: for every finite abelian extension `L/E` inside `F̄`, the image of
`w ∈ W_E` in `Gal(L/E)` is the geometric local Artin symbol of `r_E(w)`. -/
def IsGeometricReciprocityAt (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] (r : weilSubgroup (nonarchProjection F) E →* Eˣ) : Prop :=
  letI := LocalField.FiniteExtension.valuativeRel F E
  letI := LocalField.FiniteExtension.normedField F E
  letI := LocalField.FiniteExtension.isLocalField F E
  ∀ (L : IntermediateField E (AlgebraicClosure F)) [FiniteDimensional E L] [IsAbelianGalois E L]
    (w : weilSubgroup (nonarchProjection F) E),
    AlgEquiv.restrictNormalHom L (E.fixingSubgroupEquiv ⟨nonarchProjection F w, w.2⟩) =
      ClassFieldTheory.Local.Artin.geometricFiniteArtin E L (r w)

/-- The same normalization with the arithmetic Artin symbol. -/
def IsArithmeticReciprocityAt (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] (r : weilSubgroup (nonarchProjection F) E →* Eˣ) : Prop :=
  letI := LocalField.FiniteExtension.valuativeRel F E
  letI := LocalField.FiniteExtension.normedField F E
  letI := LocalField.FiniteExtension.isLocalField F E
  ∀ (L : IntermediateField E (AlgebraicClosure F)) [FiniteDimensional E L] [IsAbelianGalois E L]
    (w : weilSubgroup (nonarchProjection F) E),
    AlgEquiv.restrictNormalHom L (E.fixingSubgroupEquiv ⟨nonarchProjection F w, w.2⟩) =
      ClassFieldTheory.Local.Artin.arithmeticFiniteArtin E L (r w)

/-- Geometric reciprocity data: geometric Frobenius corresponds to uniformizers. -/
def IsGeometricReciprocity (r : Reciprocity (nonarchProjection F)) : Prop :=
  ∀ (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E],
    IsGeometricReciprocityAt F E (r E)

/-- Arithmetic reciprocity data: arithmetic Frobenius corresponds to uniformizers. -/
def IsArithmeticReciprocity (r : Reciprocity (nonarchProjection F)) : Prop :=
  ∀ (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E],
    IsArithmeticReciprocityAt F E (r E)

end Nonarchimedean

section Complex

/-- The trivial projection of the complex Weil group of the triplets. -/
abbrev complexProjection : ComplexWeil →ₜ* Gal(AlgebraicClosure ℂ/ℂ) := 1

/-- Complex reciprocity: `W_ℂ = ℂˣ` maps identically to the units of every finite
subextension, which is `ℂ` itself. -/
def complexReciprocity : Reciprocity complexProjection := fun E _ =>
  (Units.map (algebraMap ℂ E : ℂ →* E)).comp (weilSubgroup complexProjection E).subtype

end Complex

section Real

open Weil.Archimedean.RealWeil

/-- The isomorphism `ℂ ≃ₐ[ℝ] ℝ̄` through which the real Weil projection of the triplets
acts. -/
def realClosureEquiv : ℂ ≃ₐ[ℝ] AlgebraicClosure ℝ := by
  letI : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  exact IsAlgClosure.equiv ℝ ℂ (AlgebraicClosure ℝ)

theorem realWeilProjection_apply (w : RealWeil) :
    MW.realWeilProjection w = realClosureEquiv.autCongr (toGalois w) := rfl

/-- An element of the Weil group of the whole closure lies in `ℂˣ`. -/
theorem parity_eq_false_of_mem_top (E : IntermediateField ℝ (AlgebraicClosure ℝ)) (h : E = ⊤)
    (w : weilSubgroup MW.realWeilProjection E) : (w : RealWeil).parity = false := by
  subst h
  have hw : MW.realWeilProjection (w : RealWeil) ∈
      (⊤ : IntermediateField ℝ (AlgebraicClosure ℝ)).fixingSubgroup := w.2
  rw [IntermediateField.fixingSubgroup_top, Subgroup.mem_bot, realWeilProjection_apply] at hw
  rw [← toGalois_eq_one]
  apply realClosureEquiv.autCongr.injective
  rw [hw, map_one]

theorem complexPart_mul_of_parity {w : RealWeil} (hw : w.parity = false) (v : RealWeil) :
    (w * v).complexPart = w.complexPart * v.complexPart := by
  obtain ⟨z, a⟩ := w
  obtain ⟨y, b⟩ := v
  change a = false at hw
  subst hw
  change z * y * 1 = z * y
  exact mul_one _

/-- Reciprocity on the Weil group `ℂˣ` of the whole closure: the identity of `ℂˣ`,
transported to `E = ℝ̄` through `realClosureEquiv`. -/
def realTopReciprocity (E : IntermediateField ℝ (AlgebraicClosure ℝ)) (h : E = ⊤) :
    weilSubgroup MW.realWeilProjection E →* Eˣ where
  toFun w := Units.map (((IntermediateField.equivOfEq h).trans
    IntermediateField.topEquiv).symm.toMonoidHom.comp realClosureEquiv.toMonoidHom)
      (w : RealWeil).complexPart
  map_one' := map_one _
  map_mul' w v := by
    rw [← map_mul]
    congr 1
    exact complexPart_mul_of_parity (parity_eq_false_of_mem_top E h w) v

/-- Reciprocity on the real Weil group: the abelian coordinate
`z j^b ↦ (-1)^b |z|²` with values in `ℝˣ`. -/
def realBottomReciprocity (E : IntermediateField ℝ (AlgebraicClosure ℝ)) :
    weilSubgroup MW.realWeilProjection E →* Eˣ :=
  (Units.map (algebraMap ℝ E : ℝ →* E)).comp
    (abelianCoordinate.toMonoidHom.comp (weilSubgroup MW.realWeilProjection E).subtype)

/-- Real reciprocity (Tate, Number theoretic background, (1.4.3)): on the subextension
`ℝ̄ ≅ ℂ` it is the identity of `W_ℂ = ℂˣ`, and on `ℝ` it is `z ↦ z z̄`, `j ↦ -1`. -/
def realReciprocity : Reciprocity MW.realWeilProjection := fun E _ =>
  letI := Classical.propDecidable (E = ⊤)
  if h : E = ⊤ then realTopReciprocity E h else realBottomReciprocity E

end Real

end Langlands.Endoscopy.TorusLLC
