import Langlands.Representation.Geometric.CoefficientClosedSubgroupMackey
import Langlands.Representation.Geometric.ParabolicOrbitJacquet
import Langlands.Representation.Geometric.ParabolicSupportJacquetProof
import Langlands.Representation.Geometric.ParabolicSupportTransport
import Langlands.Group.GL.CompactOpen
import Langlands.Group.GL.CountabilityProof

/-! # Evaluation of the orbit comparison on a parabolic support class -/

noncomputable section

open CategoryTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Geometric

open GeneralLinear Induction

universe v z

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p}
  (T : D.TopologicalData) {n : ℕ} (B C : BlockShape n) {m : ℕ}
  (s : letI := T.topology
    OrderedDoubleCosets (B.parabolic D.Carrier) (C.parabolic D.Carrier) m)
  (i : Fin m)

local notation "E" => D.Carrier
local notation "P" => B.parabolic E
local notation "Q" => C.parabolic E
local notation "χ" => T.leviHalfCharacter B

/-- The smooth parabolic support grade identifies with compact induction from
the actual orbit stabilizer. -/
def parabolicInductionSupportOrbitIso :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    (parabolicInductionSupportFiltration.{v, z} T B C s).graded i ≅
      B.inducingFunctor χ ⋙ rawOrbitPiece P Q (s.representative i) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearNonarchimedean n
  let := T.generalLinearLocallyCompactSpace n
  let := T.generalLinearT2Space n
  let := T.generalLinearSigmaCompactSpace n
  exact (parabolicSupportGradedCompactSmoothIso.{v, z} T B C s i).symm ≪≫
    Functor.isoWhiskerLeft (B.smoothInducingFunctor χ)
      (s.coefficientSupportGradedOrbitIso (R := ℂ)
        (B.isClosed_parabolic E) (C.isClosed_parabolic E) i)

/-- The comparison on the class of an upper support section is restriction
along `q ↦ (s.representative i)⁻¹ * q`. -/
theorem parabolicInductionSupportOrbitIso_eval :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    let S := (parabolicInductionSupportFiltration.{v, z} T B C s).step i.castSucc
    let U := (parabolicInductionSupportFiltration.{v, z} T B C s).step i.succ
    ∀ (A : SmoothRep.{0, v, z} ℂ (B.Levi E)) (f : U.representation A) (q : Q),
      eval _ _
          (((parabolicInductionSupportOrbitIso T B C s i).hom.app A).hom
            ((S.quotientProjection U A).hom f)).val q =
        eval P (B.inducingRepresentation χ A.representation) f.val
          ((s.representative i)⁻¹ * q.val) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearNonarchimedean n
  let := T.generalLinearLocallyCompactSpace n
  let := T.generalLinearT2Space n
  let := T.generalLinearSigmaCompactSpace n
  let : CompactSpace (Induction.LeftQuotient P) := Parabolic.parabolicQuotientCompact D T B
  intro S U A f q
  let A₀ := (B.smoothInducingFunctor χ).obj A
  let A₁ := SmoothRep.toRep.obj A₀
  let f₀ := ((s.rawSupportStepCompactSmoothIso (R := ℂ) i.succ).inv.app A₁).hom f
  let S₀ := (s.supportFiltration (R := ℂ)).step i.castSucc
  let U₀ := (s.supportFiltration (R := ℂ)).step i.succ
  let e := s.coefficientSupportGradedOrbitIso (R := ℂ)
    (B.isClosed_parabolic E) (C.isClosed_parabolic E) i
  change eval _ _ ((e.hom.app A₀).hom ((S₀.quotientProjection U₀ A₀).hom f₀)).val q = _
  have hr := s.coefficientSupportGradedOrbitIso_hom_projection (R := ℂ)
    (B.isClosed_parabolic E) (C.isClosed_parabolic E) i A₀ f₀ q
  have hf := rawSupportCompactSmoothIso_inv_apply_val P Q (s.initialOrbits i.succ)
    (fun q _ hq => s.initialOrbits_right_invariant i.succ q hq) A₁ f
  exact hr.trans (congrArg (fun x => eval P _ x ((s.representative i)⁻¹ * q.val)) hf)

/-- The actual Jacquet support grade identifies with the normalized
coinvariants of the compact orbit piece. -/
def parabolicJacquetSupportOrbitIso
    (w : GeneralLinear n E) (hw : letI := T.topology; s.representative i = w) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    (parabolicJacquetSupportFiltration.{v, z} T B C s).graded i ≅
      B.inducingFunctor χ ⋙ rawOrbitPiece P Q w ⋙
        Parabolic.normalizedCoinvariantsFunctor C (T.leviModulus C) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  subst w
  let t := parabolicInductionSupportFiltration.{v, z} T B C s
  let eJ := supportImageQuotientIso T B C (t.step i.castSucc) (t.step i.succ)
    (fun A => t.step_le_next A i)
  exact eJ ≪≫ Functor.isoWhiskerRight (parabolicInductionSupportOrbitIso.{v, z} T B C s i)
    (Parabolic.normalizedCoinvariantsFunctor C (T.leviModulus C))

/-- The class of an upper support section in the actual Jacquet grade. -/
abbrev parabolicJacquetSupportClass :
    letI := T.topology
    let t := parabolicInductionSupportFiltration.{v, z} T B C s
    let tJ := parabolicJacquetSupportFiltration.{v, z} T B C s
    ∀ (A : SmoothRep.{0, v, z} ℂ (B.Levi E)), (t.step i.succ).representation A →
      (tJ.graded i).obj A := by
  let := T.topology
  intro t tJ A f
  exact ((tJ.step i.castSucc).quotientProjection (tJ.step i.succ) A).hom
    ⟨C.jacquetMk ((T.normalizedParabolicInductionFunctor B).obj A).representation f.val,
      f.val, f.property, rfl⟩

/-- Every vector of the Jacquet support grade has an upper support representative. -/
theorem parabolicJacquetSupportClass_surjective :
    letI := T.topology
    ∀ A : SmoothRep.{0, v, z} ℂ (B.Levi E),
      Function.Surjective (parabolicJacquetSupportClass T B C s i A) := by
  let := T.topology
  intro A q
  let t := parabolicJacquetSupportFiltration.{v, z} T B C s
  obtain ⟨x, rfl⟩ := (t.step i.castSucc).quotientProjection_surjective (t.step i.succ) A q
  obtain ⟨f, hf, he⟩ := x.property
  exact ⟨⟨f, hf⟩, congrArg (fun y =>
    ((t.step i.castSucc).quotientProjection (t.step i.succ) A).hom y) (Subtype.ext he)⟩

/-- A vector of the ambient Jacquet grade is represented by an upper support
section. Its image in the compact orbit coinvariants is the class of the
restriction of that section. -/
theorem parabolicJacquetSupportOrbitIso_on_support
    (w : GeneralLinear n E) (hw : letI := T.topology; s.representative i = w) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    let t := parabolicInductionSupportFiltration.{v, z} T B C s
    ∀ (A : SmoothRep.{0, v, z} ℂ (B.Levi E)) (f : (t.step i.succ).representation A),
      ∃ g : CompactFunctions (orbitStabilizer P Q w)
          ((B.inducingRepresentation χ A.representation).comp (stabilizerToInducing P Q w)),
        ((parabolicJacquetSupportOrbitIso T B C s i w hw).hom.app A).hom
          (parabolicJacquetSupportClass T B C s i A f) =
          Representation.Coinvariants.mk _ g ∧
        ∀ q : Q, eval _ _ g.val q =
          eval P (B.inducingRepresentation χ A.representation) f.val
            (w⁻¹ * q.val) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  intro t A f
  subst w
  let S := t.step i.castSucc
  let U := t.step i.succ
  let e := parabolicInductionSupportOrbitIso.{v, z} T B C s i
  let fQ := (S.quotientProjection U A).hom f
  let g := (e.hom.app A).hom fQ
  refine ⟨g, ?_, parabolicInductionSupportOrbitIso_eval T B C s i A f⟩
  let J := Parabolic.normalizedCoinvariantsFunctor C (T.leviModulus C)
  let y : (parabolicJacquetImageSubfunctor T B C U).representation A :=
    ⟨C.jacquetMk ((T.normalizedParabolicInductionFunctor B).obj A).representation f.val,
      f.val, f.property, rfl⟩
  change ((J.map (e.hom.app A)).hom
    (((supportImageToQuotient T B C S U).app A).hom y)) = _
  have hJ := supportImageToQuotient_on_support T B C S U A f
  have hm := Parabolic.normalizedCoinvariantsFunctor_map_mk C
    (T.leviModulus C) (e.hom.app A) fQ
  exact (congrArg (fun q => (J.map (e.hom.app A)).hom q) hJ).trans hm

end Langlands.Geometric
