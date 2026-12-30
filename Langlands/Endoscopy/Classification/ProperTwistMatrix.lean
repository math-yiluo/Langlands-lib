import Langlands.Endoscopy.Classification.ProperTwistCatalog
import Langlands.Endoscopy.Classification.ProperTwistHeads
import Langlands.Representation.Category.CentralCharacterRegularity

/-! # Determinant tests in reciprocity coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind CoTempered Langlands.Correspondence Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i f h o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p}
local instance fieldTopology (F : PadicField.{f} p) : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

/-- Identify the catalogue units with field units in coordinates where the
catalogue characters are continuous. -/
structure UnitChart (F : PadicField.{f} p) (D : ECR.Catalog.{u,v,w}) where
  units : F.Carrierˣ ≃* D.U
  continuous : ∀ η, D.character η → Continuous (η.comp units.toMonoidHom)

namespace UnitChart
variable {D : ECR.Catalog.{u,v,w}} (U : UnitChart F D)

def quasi (η) (hη : D.character η) : QuasiCharacter F :=
  ⟨η.comp U.units.toMonoidHom,U.continuous η hη⟩

theorem smooth {X : Type f} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    {n : ℕ} (ι : X ≃ₜ* Langlands.GeneralLinear n F.Carrier) (η) (hη : D.character η) :
    IsLocallyConstant fun x => (η (U.units (ι x).det) : ℂ) := by
  let χ := U.quasi η hη
  let θ := (χ.toMonoidHom.comp Langlands.GeneralLinear.determinant).comp ι.toMulEquiv.toMonoidHom
  have ho : IsOpen (θ.ker : Set X) :=
    (AssemblyTwist.isOpen_ker_quasiCharacter F χ).preimage
      ((F.canonicalTopologicalData.generalLinearDeterminant n).continuous.comp ι.continuous)
  exact (isLocallyConstant_of_isOpen_character_ker θ ho).comp Units.val

variable {X : Type f} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] (b : D.Block)
    (ι : X ≃ₜ* Langlands.GeneralLinear (D.dim b) F.Carrier)

private def reindex (n : ℕ) (hn : n = D.dim b) :
    {m : X ≃* Langlands.GeneralLinear n F.Carrier // ∀ x, (m x).det = (ι x).det} := by
  subst n
  exact ⟨ι.toMulEquiv,fun _ => rfl⟩

/-- Single-block matrix tests with the determinant in the fixed coordinates. -/
def single : GLTestChart.{u,v,w,f,f} D {b} X where
  F := F.Carrier
  units := U.units
  matrix := (reindex b ι _ (by simp [ECR.Catalog.dimension])).val
  smooth η hη := by
    simp only [(reindex b ι (D.dimension {b}) (by simp [ECR.Catalog.dimension])).property]
    exact U.smooth ι η hη

theorem det (η) (hη : D.character η) :
    (U.single b ι).detTwist η =
      ((U.quasi η hη).toMonoidHom.comp Langlands.GeneralLinear.determinant).comp
        ι.toMulEquiv.toMonoidHom := by
  ext x
  change (η (U.units ((reindex b ι (D.dimension {b}) (by simp [ECR.Catalog.dimension])).val x).det) : ℂ) =
    (η (U.units (ι x).det) : ℂ)
  rw [(reindex b ι (D.dimension {b}) (by simp [ECR.Catalog.dimension])).property x]

end UnitChart

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,f,max f h,o} K}
    {σ : ∀ b, ARep nonarchimedean (localWeilGroup F) (B.C.dim b)}
    {e : ReciprocityCandidate F} {U : UnitChart F B.C}
    {c : SupercuspidalMap.{f,0,max f h} F}

/-- The homomorphism implementing the Arthur twist is the specified pullback
through local reciprocity followed by the unit identification. -/
def ReciprocityTwists (B : PacketTable.{u,v,w,i,f,max f h,o} K)
    (σ : ∀ b, ARep nonarchimedean (localWeilGroup F) (B.C.dim b))
    (e : ReciprocityCandidate F) (U : UnitChart F B.C) : Prop :=
  ∀ η, ∀ hη : B.C.character η, (∀ z, η (B.C.conjugate z) = (η z)⁻¹) →
    TensorCatalog.TwistAt (B := B) σ η (weilCharacter F e (U.quasi η hη))

theorem ReciprocityTwists.common (h : B.ReciprocityTwists σ e U) : B.CommonTwist σ :=
  fun η hη hs => ⟨_,h η hη hs⟩

theorem GeneralLinear.HeadModels.blockTwists_of_reciprocity
    (M : B.TensorCatalog σ) (A : PacketCoordinates B) (tw : B.ReciprocityTwists σ e U)
    (ht : SupercuspidalTwistCompatibility F e c) {T : B.GeneralLinear}
    (ι : ∀ n, (T.group n).X ≃ₜ* Langlands.GeneralLinear n F.Carrier)
    (models : T.HeadModels c M.weilRow (fun n => (ι n).toMulEquiv)) (b : B.C.Block) :
    T.BlockTwists b (U.single b (ι _)) := by
  apply models.blockTwists ht
  intro η hη hs
  exact ⟨U.quasi η hη,M.weilRow_twist A tw.common η hη hs e _ (tw η hη hs) b,
    U.det b (ι _) η hη⟩

theorem GeneralLinear.matrix_twists (M : B.TensorCatalog σ) (A : PacketCoordinates B)
    (tw : B.ReciprocityTwists σ e U) (hc : SupercuspidalDeterminantCompatibility F e c)
    (ht : SupercuspidalTwistCompatibility F e c) :
    ∃ r : ∀ b, LocalGroup.Irr.{f,max f h} (matrixGroup F (B.C.dim b)),
      let T : B.GeneralLinear := ⟨matrixGroup F,r⟩
      T.FromRows F c M.weilRow ∧ T.HeadModels c M.weilRow (fun _ => MulEquiv.refl _) ∧
      ∀ b, T.BlockTwists b (U.single b (ContinuousMulEquiv.refl _)) := by
  obtain ⟨r,hr,hm⟩ := GeneralLinear.matrix_heads B M.weilRow hc
  exact ⟨r,hr,hm,GeneralLinear.HeadModels.blockTwists_of_reciprocity
    (T := ⟨matrixGroup F,r⟩) M A tw ht (fun _ => ContinuousMulEquiv.refl _) hm⟩

end PacketTable
end Langlands.Endoscopy.Classification
