import Langlands.Covering.KazhdanPatterson.OrderOneProductRealization
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.AllFieldBZ.Representation.Classification.SupercuspidalTwist
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalEmbeddingProof

/-! # Cuspidal transport and determinant twists for a degree-one cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear Classification
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The ambient topology, valuation and local-field structure of `F`, as data for the
all-field development. -/
abbrev orderOneLinearData (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
  LocalFieldData.ofInstances F

/-- The packaged carrier of `F` carries the ambient topology. -/
local instance : TopologicalSpace (AllFieldBZ.LocalFieldPackage.ofField F).Carrier :=
  (orderOneLinearData F).topology

variable {r : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
  (hn : ((1 : ℕ) : F) ≠ 0)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 650000 in
/-- The projection transport of an irreducible quasicuspidal representation is supercuspidal. -/
def orderOneSupercuspidal (A : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hi : letI := D.topology; A.obj.IsIrreducible)
    (hq : letI := D.topology; IsKPQuasicuspidal σ D hn A.obj.representation) :
    SupercuspidalRep.{u, u} (F := F) (n := r) := by
  letI := D.topology
  letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI := D.locallyCompactSpace
  letI := D.isTopologicalGroup
  let X := (orderOneToLinear σ D ε).obj A
  have hX : X.IsIrreducible := (orderOneToLinear_isIrreducible_iff σ D ε A).2 hi
  refine ⟨X, hX, (GeneralLinear.isSupercuspidal_iff_standard _).2 ⟨?_, ?_⟩⟩
  · exact (AllFieldBZ.CuspidalSupport.cuspidalEmbedding
      (AllFieldBZ.LocalFieldPackage.ofField F) (orderOneLinearData F) r X hX).1
  · intro B hB
    let C := kpParabolicTriple σ D hn B
    let q := (Jacquet.Localization.trivialEquiv A.obj.representation C.U C.M C.normalizes).toLinearEquiv
    let : Subsingleton (Jacquet.Coinvariants A.obj.representation C.U) := hq B hB
    let hL : Subsingleton (Jacquet.Localization.Coinvariants A.obj.representation C.U 1) :=
      q.injective.subsingleton
    let j := ((orderOneParabolicFunctors.{u, u} F r σ D ε B).2.some).app A
    let e := (SmoothRep.equivOfIso j).toLinearEquiv
    let hJ : Subsingleton ((kpNormalizedJacquet σ D hn ε B ⋙ orderOneLeviToLinear σ D B ε).obj A).obj :=
      hL
    exact ((B.jacquetModuleEquiv X.representation).symm.trans e.symm).injective.subsingleton

set_option backward.isDefEq.respectTransparency.types false in
/-- The covered real power character is the ordinary one after the degree-one
identification of the cover with `GL_r(F)`. -/
theorem orderOneRealPowerCharacter_symm (s : ℝ) (g : GeneralLinear r F) :
    letI := D.topology
    (kpRealPowerCharacter (projection σ) s ((orderOneCoverEquiv σ D).symm g) : ℂ) =
      ((orderOneLinearData F).determinantPowerCharacter r s g : ℂ) := by
  let := D.topology
  have he : projection σ ((orderOneCoverEquiv σ D).symm g) = g :=
    (orderOneCoverEquiv σ D).apply_symm_apply g
  rw [coe_kpRealPowerCharacter, he]
  exact congrArg (fun x : ℝ => ((x ^ s : ℝ) : ℂ))
    ((orderOneLinearData F).residueNormalizedAbsoluteValue_eq_normalizedAbs
      (GeneralLinear.determinant g : F))

set_option backward.isDefEq.respectTransparency.types false in
/-- Projection transport commutes with the real powers of the determinant character. -/
def orderOneRealTwistIso (s : ℝ) (A : KPGenuineSmoothRep.{u, u} σ D.topology ε) :
    letI := D.topology
    (orderOneToLinear σ D ε).obj ((kpRealPowerTwist (inl σ) (projection σ)
      D.continuous_projection (projection_inl σ) ε s).obj A) ≅
      ((orderOneToLinear σ D ε).obj A).twist ((orderOneLinearData F).determinantPowerCharacter r s)
        ((orderOneLinearData F).isOpen_ker_determinantPowerCharacter r s) := by
  letI := D.topology
  let e := orderOneCoverEquiv σ D
  refine SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ A.obj) (fun g => ?_))
  apply LinearMap.ext
  intro a
  change (kpRealPowerCharacter (projection σ) s (e.symm g) : ℂ) • A.obj.representation (e.symm g) a =
    ((orderOneLinearData F).determinantPowerCharacter r s g : ℂ) • A.obj.representation (e.symm g) a
  rw [orderOneRealPowerCharacter_symm σ D s g]

/-- The twist of an ordinary supercuspidal object by `|det|^s`. -/
abbrev orderOneLinearCuspidalTwist (s : ℝ) (A : SupercuspidalRep.{u, u} (F := F) (n := r)) :
    SupercuspidalRep.{u, u} (F := F) (n := r) :=
  A.twist ((orderOneLinearData F).determinantPowerCharacter r s)
    ((orderOneLinearData F).isOpen_ker_determinantPowerCharacter r s)
    ((orderOneLinearData F).ker_determinant_le_ker_determinantPowerCharacter r s)

end Langlands.KazhdanPatterson
