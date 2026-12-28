import Langlands.Stabilization.Geometric.Descent.SystemBlock

/-! # Changing the ordinary Jordan basis while retaining a specified form -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {d : RationalFibre q (A.semisimple e)} {p : RationalFibre.BoundedRep K d}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}

/-- A change of basis preserving a given vector of the original basis,
including its part and semisimple class. -/
structure PointedBlock (A : DistributionBasis χ S T) (e : A.Γ) where
  L : ∀ p c, A.Block p c
  index : (L e.1 (A.semisimple e)).index
  form : (L e.1 (A.semisimple e)).form index = A.invariant e

namespace PointedBlock

variable (M : PointedBlock A e)

def label : (assemble M.L).Γ := ⟨e.1, A.semisimple e, M.index⟩

theorem invariant : (assemble M.L).invariant M.label = A.invariant e :=
  (basis_val M.L e.1 ⟨A.semisimple e, M.index⟩).trans M.form

private theorem label_ext {A : DistributionBasis χ S T} {i j : A.Γ} (hp : i.1 = j.1)
    (hi : A.invariant i = A.invariant j) : i = j := by
  rcases i with ⟨u,i⟩
  rcases j with ⟨v,j⟩
  change u = v at hp
  subst v
  exact congrArg (Sigma.mk u) ((A.independent_partForm u).injective hi)

theorem orbital_iff (a : χ.OrbitalClass S) :
    (assemble M.L).orbital a = M.label ↔ A.orbital a = e := by
  constructor
  · intro h
    refine label_ext ?_ ?_
    · have h' := congrArg Sigma.fst h
      exact h'
    rw [← assemble_orbital M.L a, h, M.invariant]
  · intro h
    refine label_ext ?_ ?_
    · have h' := congrArg Sigma.fst h
      exact h'
    rw [assemble_orbital, M.invariant, h]

theorem elliptic_iff : M.label ∈ (assemble M.L).Γell ↔ e ∈ A.Γell := by
  simp only [DistributionBasis.Γell, Set.mem_image, M.orbital_iff]

/-- Preserve every row in an expansion at the specified vector. -/
def relabel (Y : InvariantExpansion A e K) : InvariantExpansion (assemble M.L) M.label K where
  I := Y.I
  row j := (Y.row j).relabel (fun a => (assemble_orbital M.L a).symm)
  label j := (M.orbital_iff _).mpr (Y.label j)
  meets := Y.meets
  unique := Y.unique
  covers t ht := Y.covers t ((M.orbital_iff _).mp ht)

variable {f : RawInvariant χ S} (hp : f.ProjectsOver (q := q) C e K) (hi : C.EllipticInputs)

include hp hi in
theorem projectsOver : f.ProjectsOver (q := q) (C.onBlocks M.L) M.label K := by
  rintro _ ⟨a, ha, rfl⟩ he
  exact (RawInvariant.onBlocks_projection M.L hi).mpr (hp _ ⟨a, ha, rfl⟩ he)

theorem fibreValue :
    RawInvariant.fibreValue (fun he => M.projectsOver hp hi M.label he rfl) =
      RawInvariant.fibreValue (fun he => hp e he rfl) := by
  by_cases he : e ∈ A.Γell
  · obtain ⟨Y, hy⟩ := (hp e he rfl).finite
    exact (RawInvariant.fibreValue_eq _ (M.elliptic_iff.mpr he) (M.relabel Y) hy).trans
      (RawInvariant.fibreValue_eq _ he Y hy).symm
  · exact (RawInvariant.fibreValue_zero _ (mt M.elliptic_iff.mp he)).trans
      (RawInvariant.fibreValue_zero _ he).symm

theorem aEll (hi : C.EllipticInputs) :
    (C.onBlocks M.L).aEll M.label = C.aEll e := by
  by_cases he : e ∈ A.Γell
  · obtain ⟨a, _, ha⟩ := he
    rw [← (M.orbital_iff a).mpr ha, C.onBlocks_aEll M.L hi, ha]
  · have hz : C.aEll e = 0 := by_contra fun hn => he (hi.1 e hn).1
    rw [hz]
    exact by_contra fun hn => he (M.elliptic_iff.mp
      (((C.onBlocks_inputs M.L).mpr hi).1 M.label hn).1)

section Install

variable {l : H.Index} {E : GlobalDescendant q p.s H l}
    {U : GeometricTests (E.character χ) S} {D : DistributionBasis (E.character χ) S U}
    {R : (p.descendantSlice T.arch E).GermTransport A D .ordinary}
    (I : R.BlockInput e.1 (A.semisimple e))
    (b : ↥(D.ΓunipAt (H.indices S l)))
    (hb : AgreesOn (fun g t => (p.descendantSlice T.arch E).ambientGerm A .ordinary g =
      (p.descendantSlice T.arch E).descendantGerm D .ordinary t) (A.invariant e) (D.invariant b.val))

include I hb in
private theorem mem_installed :
    A.invariant e ∈ Set.range (I.block.install e.1 (A.semisimple e)).form := by
  rw [install_self]
  change A.invariant e ∈ Set.range (orbitVector _ R.ordinary)
  rw [R.ordinary_range I.compatible, R.transported_ordinary]
  exact ⟨b, (AgreesOn.unique_ambient hb (fun _ _ ht => R.transport_eval _ ht) R.exists_test).symm⟩

/-- Installing the block at a bounded lift retains any label which matches
one unipotent coordinate on the germ. -/
def ofMatch : PointedBlock A e where
  L := I.block.install
  index := (mem_installed I b hb).choose
  form := (mem_installed I b hb).choose_spec

def ofMatchData (C' : CoefficientFamilies.{u,v,w,r} D) :
    InvariantSliceData.{u,v,w,r} (A := assemble (ofMatch I b hb).L)
      (e := (ofMatch I b hb).label) T.arch p E where
  U := U
  D := D
  C := C'
  compatible := I.compatible
  R := R.onBlocks I.block.install
  basis := I.installed

theorem ofMatch_endoscopic (C' : CoefficientFamilies.{u,v,w,r} D) :
    (ofMatchData I b hb C').term.endoscopicValue =
      (E.localDescendant S).normalizedRationalOrbit (q.index p.i)
        (rationalPoints.map (q.map p.i) p.s) I.compatible C'.aEndEll b := by
  apply (ofMatchData I b hb C').term.endoscopicValue_eq b
  have h : A.invariant e = R.ordinary b :=
    AgreesOn.unique_ambient hb (fun _ _ ht => R.transport_eval _ ht) R.exists_test
  exact ((ofMatch I b hb).invariant.trans h).trans (R.onBlocks_transport I.block.install _).symm

end Install

section Comparison

variable (B : X.RawFamilies) (hl : DescendantLevelsStatement.{u})
    (hu : UnipotentRawProjectionStatement.{u,v,w,r,u}) (ha : A.admissibleΓ e)
    (hK : HyperspecialOutside S (K p.i)) (hk : AdelicLevels (K p.i))
    (hζ : χ.TrivialOnBoundedOutside S)
    (Y : SystemSlice X (A := assemble M.L) (e := M.label) T.arch p)
    (I : Y.ComparisonInputs B f hK)

include hl hu ha hk hζ hi I in
theorem eq_term :
    RawInvariant.fibreValue (fun he => hp e he rfl) d = Y.data.term.value := by
  have h := integral_of_adelicLevels (H := G) (i := p.i) hk
  let N := Y.measuredOfProjection B hl hu hζ ha hk (M.projectsOver hp hi) I
  let W := N.sliceRows h unipotentOutside rationalUnipotentRatio hζ
    unipotentCentralProjection unipotentClass Y.elliptic
  exact (congrFun (M.fibreValue hp hi).symm d).trans
    (RawInvariant.fibreValue_of_rows _ W hK h)

include hl hu ha hk hζ hi I in
theorem eq_orbit (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A e)
    (ih : SmallerUnipotentComparison X G) {z : ℂ} (hz : Y.data.term.OrbitValue z) :
    RawInvariant.fibreValue (fun he => hp e he rfl) d = z := by
  have hs := hdim rationalComponentRatio F G Q Y.H q p.i p.s Y.l Y.E
    (fun hc => hn (p.central_iff.mpr fun _ => hc))
  have hc := Y.data.term.endoscopicValue_eq_value
    (Y.data.C.eqOn_unipotent coefficientRecursion Y.elliptic (ih _ Y.mem hs))
  exact (M.eq_term hp hi B hl hu ha hK hk hζ Y I).trans
    (hc.symm.trans ((Y.data.term.orbitValue_iff z).mp hz).symm)

end Comparison
end PointedBlock
end Langlands.Stabilization.Geometric.Descent
