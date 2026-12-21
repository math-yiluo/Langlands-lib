import Langlands.Endoscopy.Weighted.LocalModelAmbient
import Langlands.Endoscopy.Weighted.LocalModelChamber
import Langlands.Endoscopy.Weighted.LocalModelLevi
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection

/-! # Constructing a quasi-split pinned group from the ambient model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
local notation "K" => SeparableClosure F

/-- A regular invariant direction constructs the Galois pinning and the rational
Borel required to apply the Levi construction to the ambient model. -/
theorem of_ambientData {p : ℕ} [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hd : LeviDirections ρ S) (A : Ambient F π ρ) :
    ∃ C : LocalLevi π ρ S, IsQuasiSplit C.G ∧ IsQuasiSplit C.M ∧ C.Integral := by
  classical
  obtain ⟨_, l, _, hl, _, hreg, _⟩ := exists_regular_direction hd
  obtain ⟨ν, hν⟩ := exists_direction_of_weight (π := π) (ρ := ρ) A.split A.weight A.action l hl
  let b := Spec.algebraMap ↥𝒪[F] F
  let T := (CommGroupScheme.baseChange b).obj A.T
  let t : T.toGrp ⟶ A.G := (GroupScheme.baseChange b).map A.j ≫ A.model.genericIso.hom
  have ht : IsClosedSubgroup t := (A.closed.baseChange b).comp_iso A.model.genericIso
  have hmax : IsMaximalTorus t := IsMaximalTorus.of_baseChange ht A.maximalSplit
  have hr (a : A.rootIndex) :
      A.rootDatum.root' a (cocharacterLattice.baseChange (algebraBaseMap F K) T ν) ≠ 0 := by
    change A.rootDatum.toLinearMap (A.rootDatum.root a) _ ≠ 0
    rw [A.isRootDatum.1, ← A.root, hν]
    exact hreg _
  have : IsAffine A.G.X.left := isAffine_of_isAffineHom A.G.X.hom
  have : Smooth A.G.X.hom := A.reductive.smooth
  have : A.rootDatum.IsReduced := A.reduced
  have hK := connectedReductiveFieldExtensionStatement F K A.G A.reductive
  have hqs := quasiSplit_of_direction t A.isRootDatum ν hr hK A.split A.maximalSplit A.reductive
  let Q := regularPinning t A.isRootDatum ν hr hK A.split A.maximalSplit
  let L : LeviCoordinates Q.toSplitPinning D Set.univ :=
    { weight := A.weight
      index := A.index.trans (Equiv.Set.univ D.I).symm
      root := A.root
      pairing := A.pairing }
  have ha : RationalKostant.Compatible π ρ Q L :=
    ⟨preserves_regularPinning t A.isRootDatum ν hr hK A.split A.maximalSplit, A.action⟩
  have : IsAffineHom Q.torus.toGrp.X.hom := A.torusAffine
  exact of_ambient hw hd hqs A.model A.smooth A.special Q hmax L ha A.T A.j A.isTorus
    A.closed A.maximal (Iso.refl T) (Category.id_comp t).symm

end Langlands.Endoscopy.Weighted.LocalModel
