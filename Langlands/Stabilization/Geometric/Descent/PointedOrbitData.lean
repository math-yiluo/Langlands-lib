import Langlands.Stabilization.Geometric.Descent.PointedBlock
import Langlands.Stabilization.Geometric.Descent.InductionExtension
import Langlands.Stabilization.Geometric.Descent.StrictReduction

/-! # Rational descent with a separate Jordan basis at every lift -/

noncomputable section

open Langlands.Global Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block

section Fibres

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{u,v,w,r} A}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
    (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)

/-- Each contributing lift may use its own basis provided the specified
vector is retained. The projection uses the original ambient basis. -/
structure PointedOrbitData (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)
    (e : A.Γ) : Prop where
  admissible : A.admissibleΓ e
  projection : ∀ t ∈ A.Γell, A.semisimple t = A.semisimple e → t ∉ A.Γunip →
    (B.a h).Projection (q := q) C t (B.K h)
  cover : ∀ d : RationalFibre q (A.semisimple e), Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    ∃ (p : RationalFibre.BoundedRep (B.K h) d) (M : PointedBlock A e)
      (Y : SystemSlice X (A := assemble M.L) (e := M.label) T.arch p),
      Y.ComparisonInputs B (B.a h) ((B.source h).good p.i)

namespace PointedOrbitData

/-- An endoscopic inner sum for each class admitting a bounded lift. -/
def Selection (e : A.Γ) (g : RationalFibre q (A.semisimple e) → ℂ) : Prop :=
  ∀ d, Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    ∃ (p : RationalFibre.BoundedRep (B.K h) d) (M : PointedBlock A e)
      (Y : SystemSlice X (A := assemble M.L) (e := M.label) T.arch p),
      Y.ComparisonInputs B (B.a h) ((B.source h).good p.i) ∧ Y.data.term.OrbitValue (g d)

variable {B h} (O : PointedOrbitData B h e)

include O in
theorem projectsOver : (B.a h).ProjectsOver (q := q) C e (B.K h) := by
  intro t ht he
  by_cases hu : t ∈ A.Γunip
  · apply (B.source h).projection_of_unipotent ht hu
    rw [DistributionBasis.admissibleΓ, he]
    exact O.admissible
  exact O.projection t ht he hu

def values : RationalFibre q (A.semisimple e) → ℂ :=
  RawInvariant.fibreValue (fun he => O.projectsOver e he rfl)

variable (hl : DescendantLevelsStatement.{u}) (hu : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A e)
    (ih : SmallerUnipotentComparison X G)

include hl hu hdim hn ih in
theorem selection_iff (g : RationalFibre q (A.semisimple e) → ℂ) :
    Selection B h e g ↔
      ∀ d, Nonempty (RationalFibre.BoundedRep (B.K h) d) → g d = O.values d := by
  constructor
  · intro hg d hd
    obtain ⟨p, M, Y, H, hz⟩ := hg d hd
    exact (M.eq_orbit O.projectsOver (X.elliptic h) B hl hu O.admissible
      ((B.source h).good p.i) ((B.source h).adelic p.i) (B.source h).unramified Y H
      hdim hn ih hz).symm
  · intro hg d hd
    obtain ⟨p, M, Y, H⟩ := O.cover d hd
    have hz := (Y.data.term.orbitValue_iff _).mpr rfl
    have he := M.eq_orbit O.projectsOver (X.elliptic h) B hl hu O.admissible
      ((B.source h).good p.i) ((B.source h).adelic p.i) (B.source h).unramified Y H
      hdim hn ih hz
    exact ⟨p, M, Y, H, (Y.data.term.orbitValue_iff _).mpr ((hg d hd).trans he)⟩

include O hl hu hdim hn ih in
theorem unique :
    ∃! g, Selection B h e g ∧ ∀ d, IsEmpty (RationalFibre.BoundedRep (B.K h) d) → g d = 0 := by
  have hz (d) (hd : IsEmpty (RationalFibre.BoundedRep (B.K h) d)) : O.values d = 0 := by
    by_contra hne
    obtain ⟨p⟩ := RawInvariant.boundedRep_of_fibreValue_ne_zero _ hne
    exact hd.false p
  refine ⟨O.values, ⟨(O.selection_iff hl hu hdim hn ih _).mpr (fun _ _ => rfl), hz⟩, ?_⟩
  rintro g ⟨hg, hzero⟩
  funext d
  cases isEmpty_or_nonempty (RationalFibre.BoundedRep (B.K h) d) with
  | inl hd => exact (hzero d hd).trans (hz d hd).symm
  | inr hd => exact (O.selection_iff hl hu hdim hn ih _).mp hg d hd

include O hl hu hdim hn ih in
theorem descent
    (hrep : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) (fun u => u.val.2.rep) d ≠ 0 →
      Nonempty (RationalFibre.BoundedRep (B.K h) d))
    {g : RationalFibre q (A.semisimple e) → ℂ} (hg : Selection B h e g) :
    HasRationalSum (B.K h) (A.semisimple e) g (C.aEll e) := by
  intro z hz
  have hw : (fun d => fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) z d * g d) =
      (fun d => fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) z d * O.values d) := by
    funext d
    rw [RationalFibre.fibreWeight_eq z hz]
    by_cases hd : fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) (fun u => u.val.2.rep) d = 0
    · simp only [hd, zero_mul]
    rw [(O.selection_iff hl hu hdim hn ih g).mp hg d (hrep d hd)]
  have hp := fun he => O.projectsOver e he rfl
  exact ⟨(hw.trans (RawInvariant.weight_mul_fibreValue hp z hz)).symm ▸
    RawInvariant.support_fibreValue hp,
    (RawInvariant.sum_fibreValue hp (X.elliptic h) z hz).trans (congrArg finsum hw.symm)⟩

end PointedOrbitData
end Fibres

open CentralPeriod TrivialQuotient

/-- Reduction for arbitrary noncentral extended elliptic labels. Only the
noncentral part of the simply connected formula is needed upstairs. -/
theorem PointedOrbitData.eventually_reduction
    (hl : DescendantLevelsStatement.{0}) (hu : UnipotentRawProjectionStatement.{0,0,0,0,0})
    (hlevi : InvariantLeviTransportStatement) (hdim : DescendantDimensionStatement.{0})
    {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    (q : GlobalCentralExtension G Q) :
    ∀ᶠ S : Finset (Place F) in atTop,
    ∀ {H R : GlobalKGroup F} {r : GlobalCentralExtension H R}
      {ζ : q.globalKernel.Character} {ξ : r.globalKernel.Character}
      {T : GeometricTests ζ S} {U : GeometricTests ξ S} {V : GeometricTests (globalCharacter H) S}
      {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
      {B : DistributionBasis (globalCharacter H) S V}
      {M : CoefficientSystem.{0,0,0,0} F} (W : M.Resolved) (N : W.RawFamilies)
      (l : GlobalCentralExtension H G) (A : EllipticTransport M D E)
      (Z : ZExtensionReduction (q := q) (r := r) l A)
      {P : CentralPeriod ξ S} {m : P.Volume} {v : LiftVolume m}
      (J : CharacterReduction (q := r) M v B E),
      let Y := EllipticCase.toCoefficientCase ⁻¹' W.cases
      let C := A.left W.b
      let h : (⟨G, q.globalKernel, ζ, S, T, D, C⟩ : CoefficientCase F) ∈ W.cases :=
        ⟨⟨_, A.src⟩, rfl⟩
      InductionHypothesis G (strictCases G Y) →
      (¬ G.toMultipleGroup.IsQuasiSplit →
        (∀ i, (H.component i).derivedDimension = (G.component (l.index i)).derivedDimension) ∧
        Z.HasTraceSystem W.b ∧ J.ProjectionData W.b Y) →
      (¬ H.toMultipleGroup.IsQuasiSplit → H.toMultipleGroup.SimplyConnectedDerived →
        ∀ t ∈ (J.plain W.b).ΓEell, B.admissibleΓ t → ¬ CentralΓ (globalExtension H) B t →
          ∃ L : MeasuredSystem (q := globalExtension H) W (J.plain W.b) t
            rationalComponentRatio unipotentBounded, SingleDescent L.sum (J.plain W.b)) →
      ∀ a ∈ C.ΓEell, ¬ CentralΓ q D a → PointedOrbitData N h a →
        (∃! g, PointedOrbitData.Selection N h a g ∧
          ∀ d, IsEmpty (RationalFibre.BoundedRep (N.K h) d) → g d = 0) ∧
        ∀ g, PointedOrbitData.Selection N h a g →
          HasRationalSum (N.K h) (D.semisimple a) g (C.aEll a) ∧
          HasRationalSum (N.K h) (D.semisimple a) g (C.aEndEll a) := by
  filter_upwards [RationalFibre.eventually_boundedRep q inducedClassNumber rationalComponentRatio]
    with S hs
  intro H R r ζ ξ T U V D E B M W N l A Z P m v J Y C h ih hdata hplain a ha hn O
  have hsm := SmallerUnipotentComparison.of_strict (G := G) N ih
  refine ⟨O.unique hl hu hdim hn hsm, fun g hg => ?_⟩
  have hrep := hs T.arch (N.K h) (N.source h).good
    (fun i => integral_of_adelicLevels (H := G) (i := i) ((N.source h).adelic i))
    ζ (D.semisimple a)
  have hsum := O.descent hl hu hdim hn hsm hrep hg
  refine ⟨hsum, ?_⟩
  have heq : C.aEndEll a = C.aEll a := by
    by_cases hG : G.toMultipleGroup.IsQuasiSplit
    · exact DFunLike.congr_fun (((coefficientRecursion C).2.2.2.2.1 hG .elliptic a.1).1) a.2
    have hH : ¬ H.toMultipleGroup.IsQuasiSplit := mt A.quasi.mpr hG
    obtain ⟨hd, ⟨L, i, hi, hex, hk, hw, he⟩, hp⟩ := hdata hG
    have hiH : InductionHypothesis H (strictCases H Y) := by
      apply ih.strict_extension l hd
      intro t ht hlt
      exact ⟨ht, fun j k => by
        obtain ⟨u, rfl⟩ := l.bijective.surjective k
        rw [← hd]
        exact hlt j u⟩
    have hcomp : NoncentralComparison q C := by
      apply Z.reduce hlevi W.solves L i hi hex hk hw he
      intro hsc
      apply hp.reduce A.inputs W.solves hiH
      refine ⟨?_, fun hq => (hH hq).elim⟩
      intro t ht had hnc
      obtain ⟨L', hL⟩ := hplain hH hsc t ht had hnc
      exact (L'.noncentral_strict_iff hiH hdim had hnc).mp
        ((singleDescent_iff L'.sum hsc).mp hL)
    exact hcomp.1 a ha O.admissible hn
  rw [heq]
  exact hsum

end Langlands.Stabilization.Geometric.Descent
