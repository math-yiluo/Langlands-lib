import Langlands.Stabilization.Geometric.WeylOrbitalClasses
import Langlands.Stabilization.Geometric.PrincipalFlagParameters

/-! # Building the local rows of a singleton enlargement -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace Langlands.Stabilization.Geometric

open Coefficient CoefficientCase CoefficientCase.IdentityAuxiliaries UnramifiedLeviSystem

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace ArithmeticRow.Inclusion

variable {U : UnramifiedLeviSystem.{0,0,0}} {a : U.Pair} {m : U.Datum a}
    {J : ArithmeticRow A B q U a m} {ι : J.Inclusion} (L : ι.Enumeration (U.Ext a m))

/-- Work with lifts of generators of the outer group. -/
structure Enumeration.Generators where
  s : Set ι.stabilizer
  generates : Subgroup.closure (QuotientGroup.mk' ι.inner '' s) = ⊤
  weight : ∀ x ∈ s, ∀ e e', (L.lookup e).val.move x.val = (L.lookup e').val →
    U.coeff a m e = U.coeff a m e'

namespace Enumeration

def representative (g : ι.Classes) := L.lookup.symm (ι.selected g)

variable {L} (T : L.Generators)

include T in
theorem Generators.coeff (e : U.Ext a m) :
    U.coeff a m e = U.coeff a m (L.representative (ι.classify (L.lookup e))) := by
  let f (t : ι.Extension) := U.coeff a m (L.lookup.symm t)
  have hf (w : ι.Outer) (t : ι.Extension) : f t = f (ι.action w t) := by
    have hw : w ∈ Subgroup.closure (QuotientGroup.mk' ι.inner '' T.s) := by
      rw [T.generates]; exact Subgroup.mem_top _
    induction hw using Subgroup.closure_induction generalizing t with
    | mem w hw =>
      obtain ⟨x,hx,rfl⟩ := hw
      apply T.weight x hx
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact (ι.action_mk x t).symm
    | one => rw [map_one]; rfl
    | mul w u _ _ ihw ihu =>
      rw [map_mul,Equiv.Perm.mul_apply]
      exact (ihu t).trans (ihw _)
    | inv w _ ih =>
      have h := ih (ι.action w⁻¹ t)
      rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one] at h
      exact h.symm
  let g := ι.classify (L.lookup e)
  obtain ⟨x,hx⟩ := (ι.classify_eq (L.lookup e) g).mp rfl
  have he : ι.action (QuotientGroup.mk' ι.inner x) (ι.selected g) = L.lookup e :=
    Subtype.ext ((ι.action_mk x _).trans hx)
  have h := hf (QuotientGroup.mk' ι.inner x) (ι.selected g)
  rw [he] at h
  exact (congrArg (U.coeff a m) (L.lookup.symm_apply_apply e)).symm.trans h.symm

def Generators.Transport (l : J.model.Y.endoClasses J.places) : Prop :=
  ∀ x ∈ T.s, ∀ e e', (L.lookup e).val.move x.val = (L.lookup e').val →
    ∃ Z : ArithmeticMatching q U, Z.rel (J.targetEntry e l) (J.targetEntry e' l)

end Enumeration
end ArithmeticRow.Inclusion

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    (N : C.Normalization) (b : G.Classes)

/-- Check the centre ratio at one mark per orbit, using the orders
on the original and ambient lists. -/
def RepresentativeWeights : Prop :=
  ∀ g, let z := (C.relative b).base
       (C.row b).U.coeff (C.row b).a (C.row b).m ((C.row b).list.representative g) =
         (((N.sub z.1).orders z.2).center : ℂ) / (N.full.orders (C.entry b g)).center

theorem RepresentativeWeights.coeff (h : N.RepresentativeWeights b)
    (T : (C.row b).list.Generators) (e : (C.row b).U.Ext (C.row b).a (C.row b).m) :
    (C.row b).U.coeff (C.row b).a (C.row b).m e =
      (iLevi ((C.row b).list.datum e).datum (C.row b).J.D.datum : ℂ) := by
  let g := (C.row b).ι.classify ((C.row b).list.lookup e)
  rw [T.coeff e,(C.row b).T.actions.coefficient,(C.row b).T.classify_eq_lookup]
  have hm := (N.sub (C.relative b).base.1).order_eq _ (N.leviCentre b)
  have hg := N.full.order_eq _ (N.groupCentre b g)
  exact (h g).trans (congrArg₂ (fun x y : ℕ => (x : ℂ) / y) hm.symm hg.symm)

namespace Pullbacks

open IdentityAuxiliaries.Sources

variable {N b} {J : Fibres (C := C) L X}
    {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    (P : Pullbacks N J ht hs) (O : G.OrbitalAction)

def FlagComparison (z : C.family.GroupPositions)
    (i : (product N J (reference (C := C) z.1.1)).block.Index)
    (a : (C.row z.1.1).U.StableEntry) : Prop :=
  FlagCoordinate ht hs q a (N.positions.group z) (J.atFlag N z)
    ((P.group z).change.matching.index i) (fun k => Nonempty ((P.group z).ExtraTests i k))

/-- A reference transfer and the transport tests at a visible label. -/
structure Reference (b : G.Classes) (T : (C.row b).list.Generators)
    (i : ↥(product N J (reference (C := C) b)).visible) where
  x : (C.row b).J.model.Y.endoClasses (C.row b).J.places
  transport : T.Transport x
  row : ((P.prod (reference (C := C) b)).data i.val).ReferenceRow
    (R.X.atLevi (C.relative b).base.1) x
  orbital : ∀ k, (C.row b).J.model.Y.weighted (C.row b).J.model.top (C.row b).J.places k =
    R.orbitalAt (C.relative b).base.1 (row.classes k)
  products : ∀ w, P.ProductPairs O b i.val row w
  flags : ∀ (g : (C.row b).ι.Classes) w, P.FlagComparison ⟨⟨b,g⟩,w⟩ i.val
    ((C.row b).J.targetEntry ((C.row b).list.representative g) x)

def References (b : G.Classes) : Prop :=
  N.RepresentativeWeights b ∧ ∃ T : (C.row b).list.Generators,
    ∀ i, Nonempty (P.Reference O b T i)

variable {P O} (D : X.RawFamilies) (hr : R.Members X) (hk : ∀ e, (K e).Members X)
    (hc : ConjugacyMeasureStatement.{0})

include D hr hk hc in
theorem Reference.localRow {T : (C.row b).list.Generators}
    {i : ↥(product N J (reference (C := C) b)).visible} (Z : P.Reference O b T i) :
    P.LocalRow b i Z.x := by
  refine ⟨(C.row b).list.profiles_of_arithmetic (C.row b).T Z.x T.s
    (fun _ => T.generates) Z.transport,
    fun w => P.measured_of_pairs O b i.val Z.row w Z.orbital (Z.products w),?_⟩
  intro g w
  apply P.flagTest_of_extra
  exact entry_of_coordinate ht hs D hr hk hc _ _ _ _ (Z.flags g w)

include D hr hk hc in
theorem References.localRows (Z : P.References O b) : P.LocalRows b := by
  obtain ⟨h,T,ht⟩ := Z
  refine ⟨h.coeff _ _ T,fun i => ?_⟩
  obtain ⟨V⟩ := ht i
  exact ⟨V.x,V.localRow D hr hk hc⟩

end Pullbacks
end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization
end Langlands.Stabilization.Geometric
