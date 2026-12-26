import Langlands.Endoscopy.Global.AuxiliaryCharacter
import Langlands.Endoscopy.Global.AuxiliaryChangeUpToCenter
import Langlands.Endoscopy.Global.SetupChange
import Mathlib.Tactic.Group

/-! # Comparison of auxiliary embeddings by a central Weil cocycle -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor (dualAct cocharacterMap)

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

namespace CentralTwist

variable {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
  {c : W → ComplexGL L.n} (hc : IsCocycle L c)

/-- Include a central value in the dual group over the identity. -/
def value (hc : IsCocycle L c) (w : W) : L.group :=
  ⟨(c w, 1), (hc.2.1 w).1⟩

include hc in
theorem one : c 1 = 1 := by
  have h := hc.2.2 1 L.group.one_mem 1
  change c (1 * 1) = c 1 * (1 * c 1 * 1⁻¹) at h
  simpa using (mul_left_cancel (show c 1 * c 1 = c 1 * 1 by simpa using h.symm))

/-- Multiplying the first coordinate by the cocycle at the second coordinate. -/
def adjust (hc : IsCocycle L c) : L.group →* L.group where
  toFun x := value hc x.1.2 * x
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · change c 1 * 1 = 1
      rw [one hc, mul_one]
    · exact one_mul _
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · change c (x.1.2 * y.1.2) * (x.1.1 * y.1.1) = c x.1.2 * x.1.1 * (c y.1.2 * y.1.1)
      rw [hc.2.2 _ x.property]
      group
    · change 1 * (x.1.2 * y.1.2) = 1 * x.1.2 * (1 * y.1.2)
      simp

theorem continuous [ContinuousMul W] : Continuous (adjust hc) := by
  exact ((hc.1.comp continuous_subtype_val.snd |>.mul continuous_subtype_val.fst).prodMk
    (continuous_const.mul continuous_subtype_val.snd)).subtype_mk _

theorem injective : Function.Injective (adjust hc) := by
  intro x y h
  have e : 1 * x.1.2 = 1 * y.1.2 := congrArg (fun u : L.group => u.1.2) h
  change value hc x.1.2 * x = value hc y.1.2 * y at h
  rw [mul_left_cancel e] at h
  exact mul_left_cancel h

end CentralTwist

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
/-- Functoriality of continuous torus cocycles by pullback of cocharacters. -/
theorem IsContinuousDualCocycle.pullback {W : Type} [Group W] [TopologicalSpace W]
    {q : W →* Field.absoluteGaloisGroup F} {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : W → DualTorus F U} (ha : IsContinuousDualCocycle F q U a) (f : T ⟶ U) :
    IsContinuousDualCocycle F q T
      (fun w => (a w).comp (cocharacterMap F (AlgebraicClosure F) f).toMultiplicative) := by
  refine ⟨fun w w' => ?_, fun y => ha.2 (cocharacterMap F (AlgebraicClosure F) f y)⟩
  dsimp only
  rw [ha.1, MonoidHom.mul_comp, CanonicalExtension.dualAct_comp]

namespace Realization.QuasiSplitAuxiliary.Attached

open CanonicalExtension

variable {S : Setting F} {D : S.Datum} {R : Realization D}
  {pair : GlobalTorusPairingFamily F S.W} {C A B : R.QuasiSplitAuxiliary}

/-- The standard L-map takes a splitting section to a splitting section.
Both sections normalize the specified projections on the kernels. -/
def PreservesSplitting (P : Attached pair C) (Q : Attached pair A)
    (j : A.weilL.group →* C.weilL.group) : Prop :=
  ∃ (s : Field.absoluteGaloisGroup F →* ComplexGL A.galoisL.n)
    (t : Field.absoluteGaloisGroup F →* ComplexGL C.galoisL.n),
    IsSplittingSection (A.dualModel A.index) s ∧ IsSplittingSection (C.dualModel C.index) t ∧
    ∀ w (x : A.weilL.group), x.val = (s (S.projection w), w) →
      (j x).val = (t (S.projection w), w) ∧ Q.proj.map x = 1 ∧ P.proj.map (j x) = 1

/-- An arrow from the finer to the coarser extension. `lmap` goes in the
opposite direction. Its adjustment by `ratio` intertwines the embeddings. -/
structure Hom (P : Attached pair C) (Q : Attached pair A) extends UpToCenter.Hom C A where
  injective : Function.Injective lmap
  splitting : PreservesSplitting P Q lmap
  kernel : ∀ x, P.proj.map (lmap x) = (Q.proj.map x).comp
    (cocharacterMap F (AlgebraicClosure F) kernelMap).toMultiplicative
  ratio : S.W → ComplexGL C.galoisL.n
  cocycle : IsCocycle C.weilL ratio
  compare : ∀ x : D.datum.group, (C.lEmbedding x).val.1 =
    ratio x.val.2 * (lmap (A.lEmbedding x)).val.1

namespace Hom

variable {P : Attached pair C} {Q : Attached pair A} {U : Attached pair B} (h : Hom P Q)

/-- The geometric arrow on the designated groups. -/
def toMap : C.toAuxiliary.Map A.toAuxiliary := ⟨h.map, h.projection_comp⟩

/-- The adjusted L-embedding of the coarser auxiliary group in the finer one. -/
def adjusted : A.weilL.group →* C.weilL.group := (CentralTwist.adjust h.cocycle).comp h.lmap

theorem continuous_adjusted : Continuous h.adjusted :=
  (CentralTwist.continuous h.cocycle).comp h.continuous

theorem injective_adjusted : Function.Injective h.adjusted :=
  (CentralTwist.injective h.cocycle).comp h.injective

theorem adjusted_apply (x : A.weilL.group) :
    h.adjusted x = CentralTwist.value h.cocycle x.1.2 * h.lmap x := by
  change CentralTwist.value h.cocycle (h.lmap x).1.2 * h.lmap x = _
  rw [h.lies_over]

theorem adjusted_over (x : A.weilL.group) : (h.adjusted x).1.2 = x.1.2 := by
  rw [h.adjusted_apply]
  exact (one_mul _).trans (h.lies_over _)

theorem adjusted_embedding (x : D.datum.group) : h.adjusted (A.lEmbedding x) = C.lEmbedding x := by
  apply Subtype.ext
  apply Prod.ext
  · rw [h.adjusted_apply]
    change h.ratio (A.embedding x).2 * (h.lmap (A.lEmbedding x)).val.1 = _
    rw [A.lies_over]
    exact (h.compare x).symm
  · exact (h.adjusted_over _).trans ((A.lies_over x).trans (C.lies_over x).symm)

/-- Composition on the L-side is covariant in the adjusted maps. -/
theorem adjusted_comp (k : Hom Q U) :
    (h.adjusted.comp k.adjusted).comp B.lEmbedding = C.lEmbedding := by
  ext x : 1
  simp only [MonoidHom.comp_apply, k.adjusted_embedding, h.adjusted_embedding]

/-- The central factor for two successive comparisons. -/
theorem adjusted_comp_apply (k : Hom Q U) (x : B.weilL.group) :
    h.adjusted (k.adjusted x) =
      (CentralTwist.value h.cocycle x.1.2 * h.lmap (CentralTwist.value k.cocycle x.1.2)) *
        h.lmap (k.lmap x) := by
  rw [h.adjusted_apply, k.adjusted_over, k.adjusted_apply, map_mul, mul_assoc]

/-- The ratio parameter on the kernel of the finer auxiliary group. -/
def kernelRatio (w : S.W) : DualTorus F C.toAuxiliary.Kernel :=
  P.proj.map (CentralTwist.value h.cocycle w)

/-- Pullback of the old kernel parameter along the kernel map. -/
def oldParameter (w : S.W) : DualTorus F C.toAuxiliary.Kernel :=
  (Q.parameter w).comp (cocharacterMap F (AlgebraicClosure F) h.kernelMap).toMultiplicative

theorem parameter_eq : P.parameter = h.kernelRatio * h.oldParameter := by
  funext w
  obtain ⟨s, -, hs⟩ := D.datum.split
  let x : D.datum.group := ⟨s w, (hs w).1⟩
  have hw : x.val.2 = w := (hs w).2
  have hP : P.proj.map (C.lEmbedding x) = P.parameter w := (P.factors x).trans (congrArg _ hw)
  have hQ : Q.proj.map (A.lEmbedding x) = Q.parameter w := (Q.factors x).trans (congrArg _ hw)
  have ha : (A.lEmbedding x).val.2 = w := (A.lies_over x).trans hw
  rw [← hP, ← h.adjusted_embedding, h.adjusted_apply, ha]
  erw [P.proj.cocycle, h.kernel, hQ]
  change _ * dualAct S.projection.toMonoidHom (dualGalois F C.toAuxiliary.Kernel) 1 _ = _
  erw [dualAct_one_left]
  rfl

theorem oldParameter_cocycle :
    IsContinuousDualCocycle F S.projection.toMonoidHom C.toAuxiliary.Kernel h.oldParameter :=
  Q.cocycle.pullback h.kernelMap

theorem kernelRatio_cocycle :
    IsContinuousDualCocycle F S.projection.toMonoidHom C.toAuxiliary.Kernel h.kernelRatio := by
  refine ⟨fun w w' => ?_, fun y => ?_⟩
  · have he := P.cocycle.1 w w'
    rw [h.parameter_eq, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, dualAct_mul,
      h.oldParameter_cocycle.1] at he
    refine MonoidHom.ext fun m => ?_
    have hm := DFunLike.congr_fun he m
    simp only [MonoidHom.mul_apply] at hm ⊢
    rw [mul_mul_mul_comm] at hm
    exact mul_right_cancel hm
  · have ht : Continuous (CentralTwist.value h.cocycle) :=
      (h.cocycle.1.prodMk continuous_const).subtype_mk _
    exact (P.proj.continuous y).comp ht

/-- The kernel character of the finer datum is the pullback of the old
character multiplied by the character of the projected central cocycle. -/
theorem character_eq {M : S.WeilModel} (hn : M.Normalized pair) (z : C.toAuxiliary.KernelPoints) :
    C.kernelCharacter.character z = pair C.toAuxiliary.Kernel h.kernelRatio z *
      A.kernelCharacter.character (affinePointsTarget C.toAuxiliary.Kernel.toGrp
        (CommGroupScheme.groupHom h.kernelMap) (CommAlgCat.of F (Adeles F)) z) := by
  erw [P.character, Q.character, h.parameter_eq, hn.mul _ C.extension.globalKernel.induced.isTorus
    _ _ h.kernelRatio_cocycle h.oldParameter_cocycle]
  exact congrArg (_ * ·) (hn.natural _ _ C.extension.globalKernel.induced.isTorus
    A.extension.globalKernel.induced.isTorus h.kernelMap _ Q.cocycle z)

end Hom

/-- A common refinement which is the fibre product on the designated groups,
using the lift through the first standard embedding. -/
structure FibreComparison (P : Attached pair C) (Q : Attached pair A) (U : Attached pair B) where
  left : Hom P Q
  right : Hom P U
  pullback : IsPullback left.map right.map A.projection B.projection
  first : left.ratio = 1

namespace FibreComparison

variable {P : Attached pair C} {Q : Attached pair A} {U : Attached pair B}
  (m : FibreComparison P Q U)

/-- The first standard lift itself gives the embedding of the fibre product. -/
theorem left_embedding (x : D.datum.group) :
    C.lEmbedding x = m.left.lmap (A.lEmbedding x) := by
  apply Subtype.ext
  apply Prod.ext
  · rw [m.left.compare, m.first, Pi.one_apply, one_mul]
  · exact (C.lies_over x).trans ((A.lies_over x).symm.trans (m.left.lies_over (A.lEmbedding x)).symm)

theorem parameter_left : P.parameter = m.left.oldParameter := by
  funext w
  obtain ⟨s, -, hs⟩ := D.datum.split
  let x : D.datum.group := ⟨s w, (hs w).1⟩
  have hw : x.val.2 = w := (hs w).2
  have hP : P.proj.map (C.lEmbedding x) = P.parameter w := (P.factors x).trans (congrArg _ hw)
  have hQ : Q.proj.map (A.lEmbedding x) = Q.parameter w := (Q.factors x).trans (congrArg _ hw)
  rw [← hP, m.left_embedding]
  erw [m.left.kernel, hQ]
  rfl

/-- In product coordinates the ratio projects to `(a, b⁻¹)`. -/
theorem ratio_right (w : S.W) :
    m.right.kernelRatio w = m.left.oldParameter w * (m.right.oldParameter w)⁻¹ := by
  have e := congrFun (m.parameter_left.symm.trans m.right.parameter_eq) w
  rw [e, Pi.mul_apply]
  refine MonoidHom.ext fun z => ?_
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_cancel_right]

theorem character_left {M : S.WeilModel} (hn : M.Normalized pair) (z : C.toAuxiliary.KernelPoints) :
    C.kernelCharacter.character z = A.kernelCharacter.character
      (affinePointsTarget C.toAuxiliary.Kernel.toGrp (CommGroupScheme.groupHom m.left.kernelMap)
        (CommAlgCat.of F (Adeles F)) z) := by
  erw [P.character, Q.character, m.parameter_left]
  exact hn.natural _ _ C.extension.globalKernel.induced.isTorus
    A.extension.globalKernel.induced.isTorus m.left.kernelMap _ Q.cocycle z

end FibreComparison

/-- Simultaneous comparison by auxiliary data unramified outside every common set. -/
def DominationStatement {F : Type} [Field F] [NumberField F] : Prop :=
  ∀ (S : Setting F) (M : S.WeilModel) (pair : GlobalTorusPairingFamily F S.W),
    M.Normalized pair → ∀ (D : S.Datum) (R : Realization D) (A B : R.QuasiSplitAuxiliary)
      (Q : Attached pair A) (U : Attached pair B),
    ∃ (C : R.QuasiSplitAuxiliary) (P : Attached pair C), Nonempty (FibreComparison P Q U) ∧
      ∀ V : Finset (Place F), A.IsUnramifiedOutside V → B.IsUnramifiedOutside V →
        C.IsUnramifiedOutside V

end Realization.QuasiSplitAuxiliary.Attached
end Langlands.Endoscopy.Global
