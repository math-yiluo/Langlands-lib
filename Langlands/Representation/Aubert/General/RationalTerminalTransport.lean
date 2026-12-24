import Langlands.Representation.Aubert.General.RationalHomologyRank
import Langlands.Representation.Aubert.TerminalSectionModels
import Langlands.Representation.Aubert.TerminalDegreeTransport

/-! # Transport to matrix terminal presentations in matching rational coordinates -/

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "modU" => standardUnipotent_isUnimodular i ν closedU
  (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν)
local notation "monoP" => standardParabolic_monotone i ν standardParabolicOrder hG hi hν
local notation "antiU" => standardUnipotent_antitone i ν standardParabolicOrder hG hi hν


variable [LinearOrder (aubertRoots hG i ν)]

open StandardComplex ActualCutComplex Induction.BinaryTensor
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} (D : E.TopologicalData)

/-- With matching ordered cuts and input, concentration and the terminal
quotient transfer from the matrix complex to the rational complex. -/
theorem rationalTerminalTransport {n : ℕ} (X : aubertReps.{u,v} hG) (m : ℕ) :
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  letI := hi.isSplitSubtorus.mono
  letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  letI := D.topology
  ∀ (A : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear n E.Carrier)) (hA : A.HasFiniteLength)
    (e : Fin (n-1) ≃o aubertRoots hG i ν)
    (θ : RationalPoint k G.X ≃ₜ* Langlands.GeneralLinear n E.Carrier)
    (_b : X.representation.Equiv (A.representation.comp θ.toMonoidHom))
    (_h : ∀ (s : Finset (Fin (n-1))) l, (l ∈ removedFamily (parabolic i ν) (s.map e.toEquiv.toEmbedding) ↔
      θ l ∈ (shape s).parabolic E.Carrier) ∧
      (l ∈ removedFamily (unipotent i ν) (s.map e.toEquiv.toEmbedding) ↔
      θ l ∈ (shape s).unipotentSubgroup E.Carrier)),
    ((diagram D A.representation).HomologyConcentratedAt m ↔
      RationalHomologyConcentratedAt hG i ν hi hν X m) ∧
      Nonempty (Representation.Equiv ((terminalObject.{u,v} E D A hA m).val.representation.comp θ.toMonoidHom)
        (canonicalRationalTerminalObject.{u,v} hG i ν hi hν X m).representation) := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  intro A hA e θ b h
  let S := sectionFamily D A.representation
  let J := Complex.sectionFamily.{max (u+1) v,u,u}
    (removedFamily (parabolic i ν)) (removedFamily (levi i ν)) (removedFamily (unipotent i ν))
    (fun s => decP (removedFamily id s)) (fun s => closedU (removedFamily id s))
    (fun s => modU (removedFamily id s)) (removedFamily_antitone monoP) (removedFamily_monotone antiU) X
  let Q := Complex.terminalPresentation.{u,u,max (u+1) v}
    (removedFamily (parabolic i ν)) (removedFamily (levi i ν)) (removedFamily (unipotent i ν))
    (fun s => decP (removedFamily id s)) (fun s => closedU (removedFamily id s))
    (fun s => modU (removedFamily id s)) (removedFamily_antitone monoP) (removedFamily_monotone antiU) X m
  let P := terminalPresentation.{v,u} E D A hA m
  have hb : ∀ l w, b.toLinearEquiv (X.representation l w) =
      A.representation (θ l) (b.toLinearEquiv w) := fun l w => LinearMap.congr_fun (b.isIntertwining' l) w
  exact ⟨(S.reindex J e θ b.toLinearEquiv hb h).homologyConcentratedAt_iff m,
    S.terminalEquiv J e θ b.toLinearEquiv hb h P Q⟩

/-- Splitting the rational cuts into two consecutive matrix families gives
an equivariant surjection onto the external tensor of terminal quotients. -/
def rationalTerminalProductMap {a b : ℕ} (X : aubertReps.{u,v} hG) (r s : ℕ) :
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  letI := hi.isSplitSubtorus.mono
  letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  letI := D.topology
  ∀ (A : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear a E.Carrier))
    (B : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear b E.Carrier))
    (hA : A.HasFiniteLength) (hB : B.HasFiniteLength)
    (e : CutComplex.SplitOrder (Fin (a-1)) (Fin (b-1)) (aubertRoots hG i ν))
    (θ : RationalPoint k G.X ≃ₜ* (Langlands.GeneralLinear a E.Carrier × Langlands.GeneralLinear b E.Carrier))
    (_c : X.representation.Equiv ((external A.representation B.representation).comp θ.toMonoidHom))
    (_h : ∀ x y l, (l ∈ removedFamily (parabolic i ν) (e.join x y) ↔
      θ l ∈ ((shape x).parabolic E.Carrier).prod ((shape y).parabolic E.Carrier)) ∧
      (l ∈ removedFamily (unipotent i ν) (e.join x y) ↔
      θ l ∈ ((shape x).unipotentSubgroup E.Carrier).prod ((shape y).unipotentSubgroup E.Carrier))),
    { f : (canonicalRationalTerminalObject.{u,v} hG i ν hi hν X (r+s)).representation.IntertwiningMap
        ((external (terminalObject.{u,v} E D A hA r).val.representation
          (terminalObject.{u,v} E D B hB s).val.representation).comp θ.toMonoidHom) //
      Function.Surjective f } := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := D.topology
  let := D.generalLinearLocallyCompactSpace a
  let := D.generalLinearNonarchimedean a
  let := D.generalLinearLocallyCompactSpace b
  let := D.generalLinearNonarchimedean b
  intro A B hA hB e θ c h
  let S := sectionFamily D A.representation
  let R := sectionFamily D B.representation
  let := sectionFamily_compact D A.representation
  let := sectionFamily_compact D B.representation
  let J := Complex.sectionFamily.{max (u+1) v,u,u}
    (removedFamily (parabolic i ν)) (removedFamily (levi i ν)) (removedFamily (unipotent i ν))
    (fun s => decP (removedFamily id s)) (fun s => closedU (removedFamily id s))
    (fun s => modU (removedFamily id s)) (removedFamily_antitone monoP) (removedFamily_monotone antiU) X
  let Q := Complex.terminalPresentation.{u,u,max (u+1) v}
    (removedFamily (parabolic i ν)) (removedFamily (levi i ν)) (removedFamily (unipotent i ν))
    (fun s => decP (removedFamily id s)) (fun s => closedU (removedFamily id s))
    (fun s => modU (removedFamily id s)) (removedFamily_antitone monoP) (removedFamily_monotone antiU) X (r+s)
  have hc : ∀ l w, c.toLinearEquiv (X.representation l w) =
      external A.representation B.representation (θ l) (c.toLinearEquiv w) :=
    fun l w => LinearMap.congr_fun (c.isIntertwining' l) w
  apply Classical.indefiniteDescription
  exact S.terminalSurjection R J e θ c.toLinearEquiv hc h
    (terminalPresentation.{v,u} E D A hA r) (terminalPresentation.{v,u} E D B hB s) Q

end Langlands.Aubert.General.RationalPointFamily
