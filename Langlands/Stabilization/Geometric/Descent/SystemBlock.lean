import Langlands.Stabilization.Geometric.Descent.RationalBlock
import Langlands.Stabilization.Geometric.Descent.OrbitSelection

/-! # Independent ordinary Jordan bases in a resolved coefficient system -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {a : χ.OrbitalClass S}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {d : RationalFibre q (A.semisimple (A.orbital a))}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}

theorem RawInvariant.ProjectsOver.onBlocks {f : RawInvariant χ S}
    (hp : f.ProjectsOver (q := q) C (A.orbital a) K)
    (L : ∀ p c, A.Block p c) (hi : C.EllipticInputs) :
    f.ProjectsOver (q := q) (C.onBlocks L) ((assemble L).orbital a) K := by
  rintro _ ⟨b, hb, rfl⟩ he
  exact (RawInvariant.onBlocks_projection L hi).mpr (hp _ ⟨b, hb, rfl⟩ he)

/-- Only the descendant problem is required to belong to the specified
system here. The assembled ambient basis is local to the calculation. -/
structure SystemBlock (X : P.Resolved) (p : RationalFibre.BoundedRep K d)
    extends RationalBlock.{u,v,w,r} p where
  mem : toRationalBlock.data.term.problem ∈ X.cases

/-- The smaller inputs needed to compare the two inner sums. -/
def SmallerUnipotentComparison (X : P.Resolved) (G : GlobalKGroup F) : Prop :=
  ∀ t ∈ X.cases, StrictlySmaller t.G G →
    ∀ i ∈ t.C.ΓEell, i ∈ t.D.Γunip → t.D.admissibleΓ i → t.C.aEndEll i = t.C.aEll i

theorem SmallerUnipotentComparison.of_strict (B : X.RawFamilies)
    (ih : InductionHypothesis G {e | e.toCoefficientCase ∈ X.cases ∧ StrictlySmaller e.group G}) :
    SmallerUnipotentComparison X G := by
  rintro ⟨H, Z, ζ, V, U, D, L⟩ hm hs
  have hk : ∃ (R : GlobalKGroup F) (r : GlobalCentralExtension H R), Z = r.globalKernel := by
    obtain ⟨R, r, hr, _⟩ := (B.source hm).throughQuotient (Classical.choice H.nonempty)
    exact ⟨R, r, hr⟩
  obtain ⟨R, r, hr⟩ := hk
  subst Z
  have ht := ih ⟨H, R, r, ζ, V, U, D, L⟩ ⟨hm, hs⟩ (Or.inl hs)
  exact fun i hi _ ha => ht.1 i hi ha

namespace SystemBlock

variable {p : RationalFibre.BoundedRep K d} (Y : SystemBlock X p)

def slice : SystemSlice X (A := assemble Y.input.block.install)
    (e := (assemble Y.input.block.install).orbital a) T.arch p :=
  ⟨Y.H, Y.l, Y.E, Y.data, Y.mem⟩

/-- The endoscopic sum uses the full local orbit and the order of the
quotient of rational points in the denominator. -/
def endoscopic (b : Y.Unip) : ℂ :=
  (Y.E.localDescendant S).normalizedRationalOrbit (q.index p.i)
    (rationalPoints.map (q.map p.i) p.s) Y.input.compatible Y.C.aEndEll b

theorem endoscopic_eq {b : Y.Unip} (hb : Y.Matches b) :
    Y.data.term.endoscopicValue = Y.endoscopic b := by
  apply Y.data.term.endoscopicValue_eq b
  have h : A.invariant (A.orbital a) = Y.R.ordinary b :=
    AgreesOn.unique_ambient hb (fun _ _ ht => Y.R.transport_eval _ ht) Y.R.exists_test
  refine ((assemble_orbital Y.input.block.install a).trans h).trans ?_
  exact (Y.R.onBlocks_transport Y.input.block.install _).symm

theorem endoscopic_eq_value (hdim : DescendantDimensionStatement.{u})
    (hn : ¬ CentralΓ q A (A.orbital a))
    (ih : SmallerUnipotentComparison X G)
    {b : Y.Unip} (hb : Y.Matches b) : Y.endoscopic b = Y.value b := by
  have hs := hdim rationalComponentRatio F G Q Y.H q p.i p.s Y.l Y.E
    (fun hc => hn (p.central_iff.mpr fun _ => hc))
  exact (Y.endoscopic_eq hb).symm.trans
    ((Y.data.term.endoscopicValue_eq_value
      (Y.C.eqOn_unipotent coefficientRecursion Y.slice.elliptic (ih _ Y.mem hs))).trans
        (Y.value_eq hb))

end SystemBlock

namespace RationalBlock

variable (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)

/-- Original admissibility and projection over the semisimple class,
with local comparisons at one bounded lift whenever a lift exists. -/
structure SystemInputs (B : X.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)
    (a : χ.OrbitalClass S) : Prop where
  admissible : A.admissibleΓ (A.orbital a)
  projection : ∀ t ∈ A.Γell, A.semisimple t = A.semisimple (A.orbital a) → t ∉ A.Γunip →
    (B.a h).Projection (q := q) C t (B.K h)
  cover : ∀ d : RationalFibre q (A.semisimple (A.orbital a)),
    Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    ∃ (p : RationalFibre.BoundedRep (B.K h) d) (Y : SystemBlock X p),
      Y.slice.ComparisonInputs B (B.a h) ((B.source h).good p.i)

/-- At each bounded class the representative, descendant and coordinate
can be chosen separately to realize the desired endoscopic value. -/
def SystemSelection (a : χ.OrbitalClass S)
    (g : RationalFibre q (A.semisimple (A.orbital a)) → ℂ) : Prop :=
  ∀ d, Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    ∃ (p : RationalFibre.BoundedRep (B.K h) d) (Y : SystemBlock X p) (b : Y.Unip),
      Y.slice.ComparisonInputs B (B.a h) ((B.source h).good p.i) ∧
      Y.Matches b ∧ Y.endoscopic b = g d

namespace SystemInputs

variable {B h} (O : SystemInputs B h a)

include O in
theorem projectsOver : (B.a h).ProjectsOver (q := q) C (A.orbital a) (B.K h) := by
  intro t ht he
  by_cases hu : t ∈ A.Γunip
  · apply (B.source h).projection_of_unipotent ht hu
    rw [DistributionBasis.admissibleΓ, he]
    exact O.admissible
  exact O.projection t ht he hu

def values : RationalFibre q (A.semisimple (A.orbital a)) → ℂ :=
  RawInvariant.fibreValue (fun he => O.projectsOver _ he rfl)

variable (hl : DescendantLevelsStatement.{u}) (hu : UnipotentRawProjectionStatement.{u,v,w,r,u})
    {p : RationalFibre.BoundedRep (B.K h) d} (Y : SystemBlock X p)
    (I : Y.slice.ComparisonInputs B (B.a h) ((B.source h).good p.i))

include O hl hu I in
def rows : Y.Rows (B.a h) := by
  let L := Y.input.block.install
  have hi := integral_of_adelicLevels (H := G) (i := p.i) ((B.source h).adelic p.i)
  let M := Y.slice.measuredOfProjection B hl hu (B.source h).unramified O.admissible
    ((B.source h).adelic p.i) (O.projectsOver.onBlocks L (X.elliptic h)) I
  let W := M.sliceRows hi unipotentOutside rationalUnipotentRatio (B.source h).unramified
    unipotentCentralProjection unipotentClass Y.slice.elliptic
  exact ⟨W.rows, W.complete, W.raw⟩

include hl hu I in
theorem eq_value {b : Y.Unip} (hb : Y.Matches b) : O.values d = Y.value b :=
  RawInvariant.fibreValue_of_block (fun he => O.projectsOver _ he rfl)
    (X.elliptic h) Y.toRationalBlock (O.rows hl hu Y I)
    ((B.source h).good p.i)
    (integral_of_adelicLevels (H := G) (i := p.i) ((B.source h).adelic p.i)) hb

variable (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A (A.orbital a))
    (ih : SmallerUnipotentComparison X G)

include hl hu hdim hn ih in
theorem selection_iff (g : RationalFibre q (A.semisimple (A.orbital a)) → ℂ) :
    SystemSelection B h a g ↔
      ∀ d, Nonempty (RationalFibre.BoundedRep (B.K h) d) → g d = O.values d := by
  constructor
  · intro hg c hc
    obtain ⟨t, Z, b, H, hb, he⟩ := hg c hc
    exact he.symm.trans ((Z.endoscopic_eq_value hdim hn ih hb).trans
      (O.eq_value hl hu Z H hb).symm)
  · intro hg c hc
    obtain ⟨t, Z, H⟩ := O.cover c hc
    obtain ⟨b, hb⟩ := Z.exists_matches
    exact ⟨t, Z, b, H, hb, (Z.endoscopic_eq_value hdim hn ih hb).trans
      ((O.eq_value hl hu Z H hb).symm.trans (hg c hc).symm)⟩

include O hl hu hdim hn ih in
theorem unique :
    ∃! g, SystemSelection B h a g ∧
      ∀ d, IsEmpty (RationalFibre.BoundedRep (B.K h) d) → g d = 0 := by
  have hz (c) (hc : IsEmpty (RationalFibre.BoundedRep (B.K h) c)) : O.values c = 0 := by
    by_contra hne
    obtain ⟨t⟩ := RawInvariant.boundedRep_of_fibreValue_ne_zero _ hne
    exact hc.false t
  refine ⟨O.values, ⟨(O.selection_iff hl hu hdim hn ih _).mpr (fun _ _ => rfl), hz⟩, ?_⟩
  rintro g ⟨hg, hzero⟩
  funext c
  cases isEmpty_or_nonempty (RationalFibre.BoundedRep (B.K h) c) with
  | inl hc => exact (hzero c hc).trans (hz c hc).symm
  | inr hc => exact (O.selection_iff hl hu hdim hn ih g).mp hg c hc

include O hl hu hdim hn ih in
theorem descent
    (hrep : ∀ d : RationalFibre q (A.semisimple (A.orbital a)),
      fibreWeight q (A.semisimple (A.orbital a)) (q.imageLevels (B.K h))
        (fun u => u.val.2.rep) d ≠ 0 → Nonempty (RationalFibre.BoundedRep (B.K h) d))
    {g : RationalFibre q (A.semisimple (A.orbital a)) → ℂ} (hg : SystemSelection B h a g) :
    HasRationalSum (B.K h) (A.semisimple (A.orbital a)) g (C.aEll (A.orbital a)) := by
  have hs : Selection.{u,v,w,r} A a (B.K h) (B.a h) g := by
    intro c hc
    obtain ⟨t, Z, b, H, hb, he⟩ := hg c (hrep c hc)
    exact ⟨t, Z.toRationalBlock, b, ⟨O.rows hl hu Z H⟩, hb,
      (Z.endoscopic_eq_value hdim hn ih hb).symm.trans he⟩
  exact hs.descent (fun he => O.projectsOver _ he rfl) (X.elliptic h) (B.source h).good
    (fun i => integral_of_adelicLevels (H := G) (i := i) ((B.source h).adelic i))

/-- The bound on the places depends only on the ambient extension.
For a quasi-split group the elliptic recursion gives the upstairs
endoscopic coefficient directly. -/
theorem eventually_descent (q : GlobalCentralExtension G Q)
    (hl : DescendantLevelsStatement.{u}) (hu : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) :
    ∀ᶠ S : Finset (Place F) in atTop, ∀ {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
      (B : X.RawFamilies) {χ : q.globalKernel.Character} {T : GeometricTests χ S}
      {A : DistributionBasis χ S T} {C : CoefficientFamilies.{u,v,w,r} A}
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases)
      (a : χ.OrbitalClass S), SystemInputs B h a → ¬ CentralΓ q A (A.orbital a) →
      SmallerUnipotentComparison X G → ∀ g, SystemSelection B h a g →
      HasRationalSum (B.K h) (A.semisimple (A.orbital a)) g (C.aEll (A.orbital a)) ∧
      (G.toMultipleGroup.IsQuasiSplit →
        HasRationalSum (B.K h) (A.semisimple (A.orbital a)) g (C.aEndEll (A.orbital a))) := by
  filter_upwards [RationalFibre.eventually_boundedRep q inducedClassNumber rationalComponentRatio]
    with S hs
  intro P X B χ T A C h a O hn ih g hg
  have hr := hs T.arch (B.K h) (B.source h).good
    (fun i => integral_of_adelicLevels (H := G) (i := i) ((B.source h).adelic i))
    χ (A.semisimple (A.orbital a))
  have hv := O.descent hl hu hdim hn ih hr hg
  refine ⟨hv, fun hG => ?_⟩
  have hc : C.aEndEll (A.orbital a) = C.aEll (A.orbital a) :=
    DFunLike.congr_fun (((coefficientRecursion C).2.2.2.2.1 hG .elliptic (A.orbital a).1).1)
      (A.orbital a).2
  exact hc.symm ▸ hv

end SystemInputs
end RationalBlock
end Langlands.Stabilization.Geometric.Descent
