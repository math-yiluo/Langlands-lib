import Langlands.Representation.Aubert.General.GLBinaryTerminal
import Langlands.Representation.Aubert.General.GLBinaryOpposite
import Langlands.Representation.Aubert.BinaryOppositeInduction

/-! # The actual terminal quotient maps onto the reversed product -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily.GL
open GroupScheme Langlands.AlgebraicGeometry.PointTopology Shahidi ActualCutComplex

open SmoothRep Langlands.Derivative

private theorem splitCard {a b : ℕ} {I' : Type u} [LinearOrder I'] [Fintype I']
    (e : CutComplex.SplitOrder (Fin a) (Fin b) I') : Nat.card I' = a+b := by
  have h : e.join Finset.univ Finset.univ = Finset.univ := by
    ext x
    simp only [CutComplex.SplitOrder.join, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      true_and, iff_true]
    exact e.cover x
  have hc := e.card Finset.univ Finset.univ
  rw [h] at hc
  simpa only [Nat.card_eq_fintype_card, Finset.card_univ, Fintype.card_fin] using hc

/-- Compose the equivalences on both ends with the quotient in rational
coordinates and descend along the surjective group chart. -/
private def descend {M L : Type u} [Group M] [Group L] [TopologicalSpace M] [TopologicalSpace L]
    (c : M ≃ₜ* L) (S T : SmoothRep.{0,u,max (u+1) v} ℂ M)
    (X Y Z : SmoothRep.{0,u,max u v} ℂ L)
    (e : Representation.Equiv (X.representation.comp c.toMonoidHom) S.representation)
    (i : S ≅ T) (q : ChartQuotient.{u,v} c T Y) (l : Y.representation.Equiv Z.representation) :
    { f : X ⟶ Z // Function.Surjective (SmoothRep.hom f) } := by
  let t := e.trans (SmoothRep.equivOfIso i)
  let f : X.representation.IntertwiningMap Z.representation :=
    { toLinearMap := l.toLinearEquiv.toLinearMap.comp (q.map.toLinearMap.comp t.toLinearEquiv.toLinearMap)
      isIntertwining' := by
        intro g
        obtain ⟨m,rfl⟩ := c.surjective g
        apply LinearMap.ext
        intro x
        change l (q.map (t (X.representation (c m) x))) = Z.representation (c m) (l (q.map (t x)))
        have ht : t (X.representation (c m) x) = T.representation m (t x) :=
          LinearMap.congr_fun (t.isIntertwining' m) x
        have hq : q.map (T.representation m (t x)) = Y.representation (c m) (q.map (t x)) :=
          LinearMap.congr_fun (q.map.isIntertwining' m) (t x)
        rw [ht, hq]
        exact LinearMap.congr_fun (l.isIntertwining' (c m)) (q.map (t x)) }
  exact ⟨SmoothRep.ofHom f, l.toLinearEquiv.surjective.comp (q.surj.comp t.toLinearEquiv.surjective)⟩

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

variable (ζ : cocharacterLattice (splitTorus.commGroupScheme
  (Spec (CommRingCat.of E.Carrier)) (ULift (Fin (a+b)))))
local notation "matOpp" => D.normalizedOppositeParabolicInductionFunctor C

private def liftQuotient (hζ : IsStandardCocharacter diagT ν (rootSet diagT ν K) ζ) :
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  letI := D.fieldT2
  letI : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  ∀ (σ : SmoothRep.{0,u,max (u+1) v} ℂ (levi diagT ν K))
    (τ : SmoothRep.{0,u,max u v} ℂ ((C).Levi k)), ChartQuotient.{u,v} β σ τ →
      ChartQuotient.{u,v} θ ((canonicalOppositeInductionFunctor hG diagT ν hi gen K ζ hζ).obj σ) ((matOpp).obj τ) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  intro σ τ q
  have h := binaryOpposite_surjective D ha hb ζ hζ σ τ q.map.toLinearMap q.surj
    (fun m x => LinearMap.congr_fun (q.map.isIntertwining' m) x)
  exact ⟨h.choose,h.choose_spec⟩

private def terminalDescent (hζ : IsStandardCocharacter diagT ν (rootSet diagT ν K) ζ)
    (hex : RationalAubertExactStatement.{u,v}) (hop : RationalAubertOppositeInductionStatement.{u,v})
    (d l t : ℕ) (hd : Nat.card (aubertRoots hG diagT ν) - t = d)
    (ht : Nat.card (aubertRoots hG diagT ν) - d = t)
    (hl : Nat.card (aubertRoots hL iL ν) - t = l) :
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  letI := D.fieldT2
  letI : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  letI := ambientOrder k (a+b)
  letI : LinearOrder (aubertRoots hL iL ν) := binaryOrder k ha hb
  ∀ (σ : SmoothRep.{0,u,max (u+1) v} ℂ (levi diagT ν K))
    (τ : SmoothRep.{0,u,max u v} ℂ ((C).Levi k))
    (X Z : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear (a+b) k)),
    σ.HasFiniteLength → RationalHomologyConcentratedAt hG diagT ν hi gen ((indP).obj σ) d →
    Representation.Equiv (X.representation.comp (θ).toMonoidHom)
      (canonicalRationalTerminalObject.{u,v} hG diagT ν hi gen ((indP).obj σ) d).representation →
    ChartQuotient.{u,v} β (rationalLeviTerminalObject.{u,v} hG diagT ν hi gen K σ l) τ →
    ((matOpp).obj τ).representation.Equiv Z.representation →
      { f : X ⟶ Z // Function.Surjective (SmoothRep.hom f) } := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  let := ambientOrder k (a+b)
  let : LinearOrder (aubertRoots hL iL ν) := binaryOrder k ha hb
  intro σ τ X Z hσ hx e q b'
  let Y := canonicalRationalTerminalObject.{u,v} hG diagT ν hi gen ((indP).obj σ) d
  let W := rationalLeviTerminalObject.{u,v} hG diagT ν hi gen K σ l
  let i := rationalTerminalInduction hG diagT ν hi gen K hex hop ζ hζ d l t hd ht hl σ hσ hx
  exact descend.{u,v} θ Y ((canonicalOppositeInductionFunctor hG diagT ν hi gen K ζ hζ).obj W) X ((matOpp).obj τ) Z e i
    (liftQuotient.{u,v} D ha hb ζ hζ W τ q) b'

/-- Under the rational exactness and opposite-induction comparisons, the
actual terminal quotient surjects onto the reversed product in the indicated
degrees, provided the product homology is concentrated there. -/
def binaryTerminalQuotient
    (hex : RationalAubertExactStatement.{u,v}) (hop : RationalAubertOppositeInductionStatement.{u,v})
    (r s : ℕ) (hr : r+1 ≤ a) (hs : s+1 ≤ b) :
  letI := D.topology
  ∀ (A : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear a k))
    (B : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear b k))
    (hA : A.HasFiniteLength) (hB : B.HasFiniteLength)
    (h : ((D.binaryNormalizedProductFunctor a b).obj (A,B)).HasFiniteLength),
    let P := (D.binaryNormalizedProductFunctor a b).obj (A,B)
    let U := (terminalObject.{u,v} E D A hA r).val
    let V := (terminalObject.{u,v} E D B hB s).val
    let Z := (generalLinearRankCast D (Nat.add_comm b a)).obj ((D.binaryNormalizedProductFunctor b a).obj (V,U))
    (diagram D P.representation).HomologyConcentratedAt (r+s+1) →
      { f : (terminalObject.{u,v} E D P h (r+s+1)).val ⟶ Z // Function.Surjective (SmoothRep.hom f) } := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  let := ambientOrder k (a+b)
  let : LinearOrder (aubertRoots hL iL ν) := binaryOrder k ha hb
  let := (hL).isAffineHom
  let := (hiL).isSplitSubtorus.mono
  let := simpleRelativeRootFintype iL (relativeRootSystem k levG hL _ iL hiL)
    (hiL).isSplitSubtorus.1 ν
  intro A B hA hB h P U V Z hx
  have hc : Nat.card (aubertRoots hG diagT ν) = a+b-1 :=
    (Nat.card_congr (ambientEdges k (a+b)).toEquiv.symm).trans (Nat.card_fin _)
  have hl : Nat.card (aubertRoots hL iL ν) = (a-1)+(b-1) := splitCard (binaryEdges k ha hb)
  let t := a+b-1-(r+s+1)
  have hd : Nat.card (aubertRoots hG diagT ν) - t = r+s+1 := by omega
  have ht : Nat.card (aubertRoots hG diagT ν) - (r+s+1) = t := by omega
  have hl' : Nat.card (aubertRoots hL iL ν) - t = r+s := by omega
  have hstd := (standardCocharacter k G₀ hG _ diagT hi ν gen (rootSet diagT ν K)
    (rootSet_subset diagT ν K)).1
  have hc' := binaryAmbientTerminal.{u,v} D ha hb (r+s+1) A B h
  exact terminalDescent.{u,v} D ha hb hstd.choose hstd.choose_spec hex hop (r+s+1) (r+s) t hd ht hl'
    (binaryInput.{u,v} D ha hb A B) (binaryLeviTensor D ha hb U V)
    (terminalObject.{u,v} E D P h (r+s+1)).val Z (binaryInput_finite D ha hb A B hA hB)
    (hc'.1.mp hx) (Classical.choice hc'.2) (binaryLeviTerminalMap.{u,v} D ha hb r s A B hA hB)
    (oppositeBinaryEquiv D ha hb U V)

end Langlands.Aubert.General.RationalPointFamily.GL
