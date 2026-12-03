import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.KPOppositeQuotientDetection

/-! # Quotient detection after reversing the inducing blocks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Aubert.General
open Jacquet.Localization (IsLimitOfCompactSubgroups)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)

local notation "S" => kpParabolicTriple σ D hn B
local notation "R" => kpParabolicTriple σ D hn B.reverse
local notation "T" => kpOppositeParabolicTriple σ D hn B

private theorem kpParabolicTriple_radical_isLimitOfCompactSubgroups (C : BlockShape r) :
    letI := D.topology
    IsLimitOfCompactSubgroups (kpParabolicTriple σ D hn C).U := by
  let : TopologicalSpace σ.Extension := D.topology
  let I := BlockShape.leviRootSubsetEquiv r C
  rw [← kpRootShape_leviRootSubsetEquiv r C]
  exact kpStandardUnipotent_isLimitOfCompactSubgroups σ D hn I

/-- A nonzero quotient map from the induction for the reversed shape detects the
opposite inducing representation in its actual upper Jacquet module. The
identification of the inputs uses the same Levi transport as the reversal of
the split radical. -/
theorem kpNormalizedJacquet_detects_reversedInduction_image
    (g : σ.Extension) (hg : projection σ g = B.reverseMatrix F) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (hgM : ∀ x : σ.Extension, x ∈ (T).M ↔ g⁻¹ * x * g ∈ (R).M)
      (_ : ∀ x : σ.Extension, x ∈ (T).U ↔ g⁻¹ * x * g ∈ (R).U),
    ∀ (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
      (A' : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B.reverse),
      A.obj.IsIrreducible → Nonempty (A.obj ≅ (conjugationFunctor g hgM).obj A'.obj) →
      ∀ (Y : KPGenuineSmoothRep.{u, u} σ D.topology ε)
        (q : ((kpNormalizedInduction σ D hn ε B.reverse).obj A').obj ⟶ Y.obj),
        q ≠ 0 →
        SmoothRep.IsSubquotient A.obj ((kpNormalizedJacquet σ D hn ε B).obj Y).obj := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro hgM hgU A A' hA eA Y q hq
  obtain ⟨eA⟩ := eA
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups (R).U (R).closed_U
    (kpParabolicTriple_radical_isLimitOfCompactSubgroups σ D hn B.reverse)
  let eUpper := (ClosedSemidirect.trivialRadicalCharacter R).normalizedInductionIso
    (R).isSemidirectDecomposition rfl hδ A'.obj
  let eConj := inductionConjugationIsoApp (R).isSemidirectDecomposition (T).isSemidirectDecomposition
    g (kpReverse_conj_mem_oppositeParabolic_iff σ D hn B g hg) hgM hgU (R).closed_U (T).closed_U A'.obj
  let I := normalizedInductionFunctor.{u, u} (T).isSemidirectDecomposition (T).closed_U
  let e : ((kpNormalizedInduction σ D hn ε B.reverse).obj A').obj ≅ I.obj A.obj :=
    eUpper ≪≫ eConj ≪≫ I.mapIso eA.symm
  have hq' : e.inv ≫ q ≠ 0 := by
    intro he
    apply hq
    calc
      q = e.hom ≫ (e.inv ≫ q) := by simp
      _ = 0 := by simp [he]
  exact kpUpperJacquet_hasOppositeInducingSubobject σ D hn B A.obj hA Y.obj (e.inv ≫ q) hq'

end Langlands.KazhdanPatterson
