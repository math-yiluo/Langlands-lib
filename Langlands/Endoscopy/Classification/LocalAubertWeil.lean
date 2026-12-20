import Langlands.Endoscopy.Classification.LocalAubert
import Langlands.Endoscopy.ECR.DerivativeInduction

/-! # Ordinary and conjugate-dual infinitesimal data for local Aubert packets -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Parameter.GlobalGL Packet
open Langlands.VirtualRepresentation Langlands.VirtualRepresentation.Weil ExactCoefficients
open Langlands.FiniteRepresentation Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u v w i g r o l
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable

/-- Read the actual block matrices on the base Weil group in all nonunitary rows. -/
def ordinaryBlock (B : PacketTable.{u,v,w,i,g,r,o} (W := W) none)
    (G : Index (Quadratic W)) (h : G.extension = none) (b : B.C.Block) :
    ARep nonarchimedean W (B.C.dim b) := by
  cases G with
  | oddSO n => exact B.block (.oddSO n) h b
  | sp n => exact B.block (.sp n) h b
  | evenO n η hn => exact B.block (.evenO n η hn) h b
  | unitary => cases h

variable [IsTopologicalGroup W]

/-- Compatibility of the matrices across the nonunitary rows and with the pullback
of the twisting characters. The twist comparison is on the diagonal Weil representations. -/
structure OrdinaryBlocks (B : PacketTable.{u,v,w,i,g,r,o} (W := W) none) (ν : WeilNorm W) where
  rep : ∀ b, ARep nonarchimedean W (B.C.dim b)
  table : ∀ G h b, aClassOf (B.ordinaryBlock G h b) = aClassOf (rep b)
  toUnits : W →* B.C.U
  fixed : ∀ w, B.C.conjugate (toUnits w) = toUnits w
  continuous : ∀ η, B.C.character η → Continuous (η.comp toUnits)
  twist : ∀ η, B.C.character η → (∀ z, η (B.C.conjugate z) = (η z)⁻¹) → ∀ b,
    Nonempty (FiniteRepresentation.Equiv (matrixObject (diagonalWeil (rep (B.C.twist η b)) ν))
      (FiniteRepresentation.twist (η.comp toUnits) (matrixObject (diagonalWeil (rep b) ν))))

namespace OrdinaryBlocks
variable {B : PacketTable.{u,v,w,i,g,r,o} (W := W) none} {ν : WeilNorm W}
    (M : B.OrdinaryBlocks ν)

private theorem dual_twist (b : IrreducibleBasis.{u,0} W) (χ ξ : W →ₜ* ℂˣ)
    (h : ∀ w, χ w⁻¹ = ξ w) :
    dualBasisEquiv (twistBasisEquiv χ b) = twistBasisEquiv ξ (dualBasisEquiv b) := by
  apply basis_ext
  apply forgetPropertyClass_injective _
  change underlyingClass _ (dualBasisEquiv (twistBasisEquiv χ b)) =
    underlyingClass _ (twistBasisEquiv ξ (dualBasisEquiv b))
  rw [underlyingClass_dualBasisEquiv, underlyingClass_twistBasisEquiv,
    underlyingClass_twistBasisEquiv, underlyingClass_dualBasisEquiv]
  generalize underlyingClass _ b = C
  induction C using Quotient.inductionOn with | h A
  refine Quotient.sound ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ _) ?_⟩
  intro w
  apply LinearMap.ext
  intro ℓ
  apply LinearMap.ext
  intro x
  change Module.Dual ℂ A.obj at ℓ
  change ℓ ((χ w⁻¹ : ℂ) • A.representation w⁻¹ x) = (ξ w : ℂ) * ℓ (A.representation w⁻¹ x)
  rw [h, map_smul]
  rfl

/-- The `E = F` infinitesimal data use the full dual of the Weil representation. -/
def data : InfinitesimalData.{u,v,w,max u 1} B.C where
  Class := IrreducibleBasis.{u,0} W
  dual := dualBasisEquiv
  invol := dualBasisEquiv_apply_apply
  classes b := matrixConstituents (diagonalWeil (M.rep b) ν)
  twist η hη h := by
    let χ : W →ₜ* ℂˣ := ⟨η.comp M.toUnits, M.continuous η hη⟩
    refine ⟨twistBasisEquiv χ, fun b => dual_twist b χ χ ?_, fun b => ?_⟩
    · intro w
      change η (M.toUnits w⁻¹) = η (M.toUnits w)
      rw [map_inv, map_inv, ← h, M.fixed]
    · rw [diagonalWeil_constituents, diagonalWeil_constituents]
      refine Eq.trans ?_ (weilConstituents_twist χ ⟨_, diagonalWeil_continuous ν (M.rep b)⟩)
      exact weilConstituents_equiv (M.twist η hη h b).some

/-- A good block in tensor coordinates, up to simultaneous matrix conjugacy. -/
structure Tensor (b : B.C.Block) where
  φ : LRep nonarchimedean W (B.C.lDim b)
  A : ARep nonarchimedean W (B.C.dim b)
  eq : aClassOf (M.rep b) = aClassOf A
  formula : TensorFormula ⟨_, B.C.lPos b⟩ ⟨_, B.C.arthurPos b⟩ φ A.val
  simple : (matrixObject (wdWeil ν φ)).IsIrreducible
  selfDual : Nonempty (FiniteRepresentation.Equiv (matrixObject (wdWeil ν φ))
    (dual (matrixObject (wdWeil ν φ))))

namespace Tensor
variable {M} {b : B.C.Block} (X : M.Tensor b)

def base : IrreducibleBasis.{u,0} W := basisOf ⟨_, wdWeil_matrixContinuous (m := ⟨_, B.C.lPos b⟩) ν X.φ⟩ X.simple

theorem fixed : dualBasisEquiv X.base = X.base := by
  apply basis_ext
  apply forgetPropertyClass_injective _
  change underlyingClass _ (dualBasisEquiv X.base) = underlyingClass _ X.base
  rw [underlyingClass_dualBasisEquiv]
  exact Quotient.sound ⟨X.selfDual.some.symm⟩

def weights : WeightString M.data.dual (B.C.arthurDim b) where
  entry j := twistBasisEquiv (ν.arthurWeight ⟨_, B.C.arthurPos b⟩ j) X.base
  reverse j := by
    change dualBasisEquiv _ = _
    rw [dual_twist X.base _ (ν.arthurWeight ⟨_, B.C.arthurPos b⟩ j.rev) _, X.fixed]
    intro w
    let ev (x : W) : (W →ₜ* ℂˣ) →* ℂˣ :=
      { toFun := fun χ => χ x, map_one' := rfl, map_mul' := fun _ _ => rfl }
    let d := B.C.arthurDim b
    change ev w⁻¹ (ν.halfCharacter ^ ((d : ℤ) - 1 - 2 * j.val)) =
      ev w (ν.halfCharacter ^ ((d : ℤ) - 1 - 2 * j.rev.val))
    have he : (d : ℤ) - 1 - 2 * j.rev.val = -((d : ℤ) - 1 - 2 * j.val) := by
      rw [Fin.val_rev]; dsimp [d]; omega
    rw [he, map_zpow, map_zpow, zpow_neg]
    change ν.halfCharacter w⁻¹ ^ _ = (ν.halfCharacter w ^ _)⁻¹
    rw [map_inv, inv_zpow]

theorem classes : M.data.classes b = X.weights.classes := by
  obtain ⟨g,hg⟩ := Quotient.exact X.eq
  change matrixConstituents (diagonalWeil (M.rep b) ν) = _
  have he : matrixConstituents (wdWeil ν X.φ) = {X.base} :=
    (show matrixConstituents (wdWeil ν X.φ) = weilConstituents ⟨_,wdWeil_matrixContinuous (m := ⟨_, B.C.lPos b⟩) ν X.φ⟩
      from dite_eq_left (wdWeil_matrixContinuous (m := ⟨_, B.C.lPos b⟩) ν X.φ)).trans (weilConstituents_irreducible _ X.simple)
  refine (diagonalWeil_constituents_congr ν (M.rep b) X.A g hg).trans ?_
  refine (diagonalWeil_tensor (m := ⟨_, B.C.lPos b⟩) (n := ⟨_, B.C.arthurPos b⟩) ν X.φ X.A X.formula).trans ?_
  erw [he, WeightString.classes]
  apply Finset.sum_congr rfl
  intro j _
  exact Multiset.map_singleton _ _

end Tensor

private theorem dual_classes (A D : ContinuousObjects.{u,0} W)
    (e : FiniteRepresentation.Equiv D.val (dual A.val)) :
    weilConstituents D = (weilConstituents A).map dualBasisEquiv := by
  have he : dualLatticeEquiv (coefficients A) = coefficients D := by
    apply realizeExact_injective
    rw [realizeExact_dualLatticeEquiv, coefficients, coefficients, realizeExact_seriesSum,
      realizeExact_seriesSum]
    erw [ExactGrothendieckGroup.continuousDual_ofRepresentation]
    exact ExactGrothendieckGroup.ofRepresentation_eq_of_equiv _ e.symm
  apply Multiset.ext.mpr
  intro b
  obtain ⟨b,rfl⟩ := dualBasisEquiv.surjective b
  rw [Multiset.count_map_eq_count' _ _ dualBasisEquiv.injective]
  apply Nat.cast_injective (R := ℤ)
  rw [weilConstituents_count, weilConstituents_count, ← he, dualLatticeEquiv_coefficient]

/-- The good tensor presentations and duality on the other diagonal Weil matrices
suffice for the exchanged row. -/
def row {x : Key (W := W) none} (d : B.Swap x)
    (good : ∀ j, M.Tensor ((B.P x).block j))
    (bad : ∀ b ∈ (B.P x).bad, Nonempty (FiniteRepresentation.Equiv
      (matrixObject (diagonalWeil (M.rep (B.C.dualConj b)) ν))
      (dual (matrixObject (diagonalWeil (M.rep b) ν))))) : B.AubertRow M.data x where
  swap := d
  weights j := (good j).weights
  good j := (good j).classes
  bad b hb := by
    change matrixConstituents (diagonalWeil (M.rep (B.C.dualConj b)) ν) =
      (matrixConstituents (diagonalWeil (M.rep b) ν)).map dualBasisEquiv
    rw [diagonalWeil_constituents, diagonalWeil_constituents]
    exact dual_classes _ _ (bad b hb).some

end OrdinaryBlocks
end PacketTable

section Quadratic
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {s : QuadraticWeilLift F E} {C : ECR.Catalog.{u,v,w}}

/-- Conjugate duality on the Weil subgroup with a lift of the quadratic involution. -/
def InfinitesimalData.ofQuadratic (R : ECR.WeilCatalog C s) : InfinitesimalData.{u,v,w,max l 1} C where
  Class := IrreducibleBasis.{l,0} (weilSubgroup F E)
  dual := s.conjugateDual
  invol := s.conjugateDual_involutive
  classes := R.classes
  twist η hη h := by
    let χ := R.pull.character η hη
    exact ⟨twistBasisEquiv χ, fun b => s.conjugateDual_twist b χ χ (R.pull.selfDual η hη h),
      R.classes_twist η hη h⟩

namespace PacketTable
variable {q : Quadratic W} {B : PacketTable.{u,v,w,i,g,r,o} (some q)}
    {R : ECR.WeilCatalog B.C s} {x : Key (some q)}

def AubertRow.ofQuadratic (d : B.Swap x) (H : ECR.WeilDecomposition R (B.P x)) :
    B.AubertRow (.ofQuadratic R) x where
  swap := d
  weights := H.weights
  good := H.classes_good
  bad := H.classes_paired

/-- Apply the derivative sign equation to the same original occurrences. -/
theorem AubertRow.star_of_derivatives (d : B.Swap x) (H : ECR.WeilDecomposition R (B.P x))
    (J : B.Duality) (A : ECR.DerivativeFamily.{u,v,w,i,l,g,max g (r+1),o} R B.S)
    (mem : ∀ j, A.allows ⟨B.P x, H, d.old, j, J.sign _⟩) :
    (AubertRow.ofQuadratic d H).Star J := fun j => A.star (mem j)

end PacketTable
end Quadratic
end Langlands.Endoscopy.Classification
