import Langlands.Representation.Aubert.General.GLBinaryInduction
import Langlands.Representation.Aubert.General.GLAmbientCuts
import Langlands.Representation.Aubert.General.RationalTerminalInduction
import Langlands.Representation.Aubert.General.RationalTerminalTransport

/-! # Ambient and Levi terminal maps for the rational two-block input -/

noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily.GL
open GroupScheme Langlands.AlgebraicGeometry.PointTopology Shahidi ActualCutComplex

/-- A quotient map in two systems of group coordinates. -/
structure ChartQuotient {M L : Type u} [Group M] [Group L]
    [TopologicalSpace M] [TopologicalSpace L] (c : M ≃ₜ* L)
    (X : SmoothRep.{0,u,max (u+1) v} ℂ M) (Y : SmoothRep.{0,u,max u v} ℂ L) where
  map : X.representation.IntertwiningMap (Y.representation.comp c.toMonoidHom)
  surj : Function.Surjective map

/-- Pass from Levi scheme coordinates to the subgroup and then block coordinates. -/
private def changeCoordinates {H M L P : Type u}
    [Group H] [Group M] [Group L] [Group P]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace L] [TopologicalSpace P]
    (e : H ≃ₜ* M) (c : M ≃ₜ* L) (l : L ≃ₜ* P)
    (S : SmoothRep.{0,u,max (u+1) v} ℂ H) (Y : SmoothRep.{0,u,max u v} ℂ L)
    {W : Type (max u v)} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ P W)
    (y : Y.representation.Equiv (ρ.comp l.toMonoidHom))
    (F : { f : S.representation.IntertwiningMap (ρ.comp ((e.trans c).trans l).toMonoidHom) //
      Function.Surjective f }) :
    ChartQuotient.{u,v} c ((SmoothRep.pullbackFunctor e.symm).obj S) Y := by
  obtain ⟨f,hf⟩ := F
  refine ⟨{ toLinearMap := y.symm.toLinearEquiv.toLinearMap.comp f.toLinearMap,
            isIntertwining' := ?_ }, y.symm.toLinearEquiv.surjective.comp hf⟩
  intro m
  apply LinearMap.ext
  intro x
  have h : f (S.representation (e.symm m) x) = ρ (l (c (e (e.symm m)))) (f x) :=
    LinearMap.congr_fun (f.isIntertwining' (e.symm m)) x
  rw [e.apply_symm_apply] at h
  change y.symm (f (S.representation (e.symm m) x)) = Y.representation (c m) (y.symm (f x))
  rw [h]
  exact LinearMap.congr_fun (y.symm.isIntertwining' (c m)) (f x)

section Levi

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

variable (K : Finset (aubertRoots hG i ν))
local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => leviAubertTorus hG i ν K
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K
local notation "eL" => leviRationalPointHomeomorph i ν K

variable [LinearOrder (aubertRoots (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
  (leviAubertTorus hG i ν K) ν)]

open Induction.BinaryTensor Langlands.Derivative

private def leviCoordinates {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} (D : E.TopologicalData)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (r s : ℕ) :
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  haveI := (hL).isAffineHom
  letI : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) := pointTopology
  letI := (hiL).isSplitSubtorus.mono
  letI := simpleRelativeRootFintype iL
    (relativeRootSystem k (Standard.leviScheme i ν (rootSet i ν K)) hL _ iL hiL)
    (hiL).isSplitSubtorus.1 ν
  letI := D.topology
  ∀ (c : levi i ν K ≃ₜ* (twoBlocks a b ha hb).Levi E.Carrier)
    (σ : SmoothRep.{0,u,max (u+1) v} ℂ (levi i ν K))
    (A : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear a E.Carrier))
    (B : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear b E.Carrier))
    (hA : A.HasFiniteLength) (hB : B.HasFiniteLength)
    (e : CutComplex.SplitOrder (Fin (a-1)) (Fin (b-1)) (aubertRoots hL iL ν)),
    let θ := ((eL).trans c).trans (twoBlockLeviContinuousEquiv ha hb E.Carrier)
    let X := (SmoothRep.pullbackFunctor eL).obj σ
    X.representation.Equiv ((external A.representation B.representation).comp θ.toMonoidHom) →
    (∀ x y z, (z ∈ StandardComplex.removedFamily (parabolic iL ν) (e.join x y) ↔
      θ z ∈ ((shape x).parabolic E.Carrier).prod ((shape y).parabolic E.Carrier)) ∧
      (z ∈ StandardComplex.removedFamily (unipotent iL ν) (e.join x y) ↔
      θ z ∈ ((shape x).unipotentSubgroup E.Carrier).prod ((shape y).unipotentSubgroup E.Carrier))) →
    ChartQuotient.{u,v} c (rationalLeviTerminalObject.{u,v} hG i ν hi hν K σ (r+s))
      (binaryLeviTensor D ha hb (terminalObject.{u,v} E D A hA r).val (terminalObject.{u,v} E D B hB s).val) := by
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let := (hL).isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) := pointTopology
  let := (hiL).isSplitSubtorus.mono
  let := simpleRelativeRootFintype iL
    (relativeRootSystem k (Standard.leviScheme i ν (rootSet i ν K)) hL _ iL hiL)
    (hiL).isSplitSubtorus.1 ν
  let := D.topology
  intro c σ A B hA hB e θ X hc hm
  let U := (terminalObject.{u,v} E D A hA r).val
  let V := (terminalObject.{u,v} E D B hB s).val
  let F := rationalTerminalProductMap.{u,v} hL iL ν hiL hνL D X r s A B hA hB e θ hc hm
  exact changeCoordinates.{u,v} eL c (twoBlockLeviContinuousEquiv ha hb E.Carrier)
    (canonicalRationalTerminalObject.{u,v} hL iL ν hiL hνL X (r+s))
    (binaryLeviTensor D ha hb U V) (external U.representation V.representation)
    (leviTensorEquiv D ha hb U V) F

end Levi

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} (D : E.TopologicalData)
variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
local notation "k" => E.Carrier
local notation "C" => twoBlocks a b ha hb
local notation "G₀" => GroupScheme.GeneralLinear.groupScheme (Fin (a+b)) (CommRingCat.of k)
local notation "diagT" => GroupScheme.GeneralLinear.diagonalTorus (Fin (a+b)) (CommRingCat.of k)
local notation "ν" => upperCocharacter k (a+b)
local notation "hν" => upperCocharacter_strictAnti k (a+b)
local notation "hG" => isConnectedReductive_generalLinear k (Fin (a+b))
local notation "hi" => GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin (a+b)) k
local notation "gen" => upperCocharacter_generic k (a+b)
local notation "K" => binaryRoots k ha hb
local notation "θ" => GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv (a+b) k
local notation "hL" => aubertLeviScheme_isConnectedReductive hG diagT ν hi gen K
local notation "iL" => leviAubertTorus hG diagT ν K
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG diagT ν hi K
local notation "genL" => leviAubertTorus_isGenericCocharacter hG diagT ν hi gen K
local notation "eL" => leviRationalPointHomeomorph diagT ν K
local notation "levG" => Standard.leviScheme diagT ν (rootSet diagT ν K)
local notation "β" => binaryLeviBlocks k ha hb
local notation "χ" => twoBlockLeviContinuousEquiv ha hb k
local notation "indP" => canonicalStandardInductionFunctor hG diagT ν hi gen K

open SmoothRep Langlands.Derivative Induction.BinaryTensor

/-- In any degree the ordered ambient cuts give the same concentration condition
and terminal representation for the two realizations of standard induction. -/
theorem binaryAmbientTerminal (m : ℕ) :
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  letI := D.fieldT2
  letI : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  letI := ambientOrder k (a+b)
  ∀ (A : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear a k))
    (B : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear b k))
    (h : ((D.binaryNormalizedProductFunctor a b).obj (A,B)).HasFiniteLength),
    let X := (indP).obj (binaryInput.{u,v} D ha hb A B)
    let Y := (D.binaryNormalizedProductFunctor a b).obj (A,B)
    ((diagram D Y.representation).HomologyConcentratedAt m ↔
      RationalHomologyConcentratedAt hG diagT ν hi gen X m) ∧
      Nonempty (Representation.Equiv ((terminalObject.{u,v} E D Y h m).val.representation.comp
        (θ).toMonoidHom) (canonicalRationalTerminalObject.{u,v} hG diagT ν hi gen X m).representation) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  let := ambientOrder k (a+b)
  let := simpleRelativeRootFintype diagT (relativeRootSystem k G₀ hG _ diagT hi)
    (hi).isSplitSubtorus.1 ν
  intro A B h
  let c := binaryInductionEquiv.{u,v} D ha hb A B
  exact rationalTerminalTransport.{u,v} hG diagT ν hi gen D
    ((indP).obj (binaryInput.{u,v} D ha hb A B)) m ((D.binaryNormalizedProductFunctor a b).obj (A,B)) h
    (ambientEdges k (a+b)) θ c (ambient_mem k (a+b))

/-- The rational Levi quotient maps onto the two-block matrix Levi tensor
of the factor quotients. -/
def binaryLeviTerminalMap (r s : ℕ) :
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  letI := D.fieldT2
  letI : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  letI : LinearOrder (aubertRoots hL iL ν) := binaryOrder k ha hb
  ∀ (A : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear a k))
    (B : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear b k))
    (hA : A.HasFiniteLength) (hB : B.HasFiniteLength),
    ChartQuotient.{u,v} β (rationalLeviTerminalObject.{u,v} hG diagT ν hi gen K
      (binaryInput.{u,v} D ha hb A B) (r+s))
      (binaryLeviTensor D ha hb (terminalObject.{u,v} E D A hA r).val
        (terminalObject.{u,v} E D B hB s).val) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  let := (hL).isAffineHom
  let : TopologicalSpace (RationalPoint k (levG).X) := pointTopology
  let := binaryOrder k ha hb
  let := (hiL).isSplitSubtorus.mono
  let := simpleRelativeRootFintype iL (relativeRootSystem k levG hL _ iL hiL)
    (hiL).isSplitSubtorus.1 ν
  intro A B hA hB
  let X := (SmoothRep.pullbackFunctor eL).obj (binaryInput.{u,v} D ha hb A B)
  let c := liftedBinaryInputEquiv.{u,v} D ha hb A B
  let hc : X.representation.Equiv ((external A.representation B.representation).comp
      (binaryPoints k ha hb).toMonoidHom) :=
    Representation.Equiv.mk c.toLinearEquiv (fun l => c.isIntertwining' (β (eL l)))
  exact leviCoordinates.{u,v} hG diagT ν hi gen K D ha hb r s β
    (binaryInput.{u,v} D ha hb A B) A B hA hB (binaryEdges k ha hb) hc (binary_mem k ha hb)

end Langlands.Aubert.General.RationalPointFamily.GL
