import Langlands.Stabilization.Geometric.PrincipalOrdinaryTransport
import Langlands.Stabilization.Geometric.ArithmeticExtensionGenerators

/-! # Arithmetic matching by recursion on nonprincipal extensions -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.Stabilization.Geometric
open CoefficientCase UnramifiedLeviSystem

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {q : FinitePlace F} {U : UnramifiedLeviSystem.{0,0,0}} {a b : U.StableEntry}
    {A B : CoefficientCase.{0,0,0,0} F}

namespace UnramifiedLeviSystem

namespace PrincipalModel

variable {ha : U.QuasiSplit a.1} {hb : U.QuasiSplit b.1}
    (P : PrincipalModel q a ha) (Q : PrincipalModel q b hb)

theorem target_branch (i : U.Other a.1 ha) : P.J.targetEntry i.val P.l = U.branch a ha i := by
  unfold ArithmeticRow.targetEntry branch
  rw [P.label]

def ordinaryRefl : P.OrdinaryTransport P where
  index := Equiv.refl _
  scale _ := 1
  transfer _ := (one_mul _).symm
  weighted _ := (one_mul _).symm

def cosetRefl : P.CosetTransport P where
  matrix := MulEquiv.refl _
  continuous := continuous_id
  inverse := continuous_id
  weil := MulEquiv.refl _
  ambient := Set.image_id _
  levi := Set.image_id _
  forward i := ⟨i,P.representative_mem i⟩
  backward i := ⟨i,P.representative_mem i⟩

theorem cosetRefl_iff (i j) : P.cosetRefl.matrix (P.representative i) ∈ P.coset j ↔ i = j := by
  refine ⟨fun h => ?_,?_⟩
  · exact P.cosets.injective (Subtype.ext ((Set.image_id (P.coset i)).symm.trans
      (P.cosetRefl.image_eq h)))
  · rintro rfl
    exact P.representative_mem i

variable {P Q}

theorem OrdinaryTransport.other_iff (D : P.OrdinaryTransport Q) (T : P.CosetTransport Q)
    (i : U.Other a.1 ha) (j : U.Other b.1 hb) :
    T.matrix (P.representative i.val) ∈ Q.coset j.val ↔ (D.change T).other i = j := by
  rw [← T.move_iff]
  have h : T.move (P.cosets i.val) = Q.cosets ((D.change T).other i).val :=
    (D.change T).move_index _
  rw [h,Q.cosets.injective.eq_iff,Subtype.val_inj]

end PrincipalModel

/-- A finite comparison of the two recursion trees. Only nonprincipal
extensions whose semisimple representatives meet after transport have
children. Inactive entries have no children. -/
inductive BranchComparison (q : FinitePlace F) (U : UnramifiedLeviSystem.{0,0,0}) :
    U.StableEntry → U.StableEntry → Prop where
  | inactive {a b : U.StableEntry} (ha : ¬ (U.QuasiSplit a.1 ∧ U.Unramified a.1))
      (hb : ¬ (U.QuasiSplit b.1 ∧ U.Unramified b.1)) : BranchComparison q U a b
  | active {a b : U.StableEntry} (ha : U.QuasiSplit a.1 ∧ U.Unramified a.1)
      (hb : U.QuasiSplit b.1 ∧ U.Unramified b.1)
      (P : PrincipalModel q a ha.1) (Q : PrincipalModel q b hb.1)
      (D : P.OrdinaryTransport Q) (T : P.CosetTransport Q)
      (next : ∀ (i : U.Other a.1 ha.1) (j : U.Other b.1 hb.1),
        T.matrix (P.representative i.val) ∈ Q.coset j.val →
        BranchComparison q U (P.J.targetEntry i.val P.l) (Q.J.targetEntry j.val Q.l)) :
      BranchComparison q U a b

namespace BranchComparison

variable (q U)

def arithmetic : ArithmeticMatching q U where
  rel := BranchComparison q U
  active _ _ h := by
    cases h with
    | inactive ha hb => exact iff_of_false ha hb
    | active ha hb => exact iff_of_true ha hb
  models _ _ h ha _ := by
    cases h with
    | inactive hn => exact (hn ha).elim
    | active _ _ P Q D T next =>
      refine ⟨P,Q,D.change T,fun i => ?_⟩
      rw [← P.target_branch,← Q.target_branch]
      exact next i _ ((D.other_iff T i _).mpr rfl)

variable {q U}

theorem exists_matching (h : BranchComparison q U a b) : ∃ T : ArithmeticMatching q U, T.rel a b :=
  ⟨arithmetic q U,h⟩

theorem stable (h : BranchComparison q U a b) :
    U.stableFunction a.1 a.2 = U.stableFunction b.1 b.2 :=
  (arithmetic q U).matching.stable a b h

/-- A single direct comparison suffices when the source Levi centre
contributes only central elements to the ambient group. -/
theorem of_centralImage (ha : U.QuasiSplit a.1 ∧ U.Unramified a.1)
    (hb : U.QuasiSplit b.1 ∧ U.Unramified b.1)
    {P : PrincipalModel q a ha.1} {Q : PrincipalModel q b hb.1}
    (D : P.OrdinaryTransport Q) (T : P.CosetTransport Q) (hc : P.ι.CentralImage) :
    BranchComparison q U a b := by
  have := P.ι.subsingleton_of_centralImage hc
  exact active ha hb P Q D T fun i => (i.property (P.list.lookup.injective
    (Subsingleton.elim _ _))).elim

/-- Diagonal comparisons need principal models only at active entries
reachable from the starting label. -/
theorem diagonal (S : Set U.StableEntry) (hs : a ∈ S)
    (m : ∀ c ∈ S, ∀ h : U.QuasiSplit c.1 ∧ U.Unramified c.1,
      Nonempty (PrincipalModel q c h.1))
    (closed : ∀ c ∈ S, ∀ h : U.QuasiSplit c.1 ∧ U.Unramified c.1,
      ∀ i, U.branch c h.1 i ∈ S) : BranchComparison q U a a := by
  induction a using (measure fun c : U.StableEntry => U.dimension c.1).wf.induction with
  | h c ih =>
    by_cases h : U.QuasiSplit c.1 ∧ U.Unramified c.1
    · obtain ⟨P⟩ := m c hs h
      apply active h h P P P.ordinaryRefl P.cosetRefl
      intro i j he
      have hij : i = j := Subtype.ext ((P.cosetRefl_iff _ _).mp he)
      subst j
      rw [P.target_branch]
      exact ih _ (U.dimension_lt c.1 h.1 i.val i.property) (closed c hs h i)
    · exact inactive h h

end BranchComparison
end UnramifiedLeviSystem

namespace ArithmeticRow.Inclusion.Enumeration

variable {p : U.Pair} {m : U.Datum p} {J : ArithmeticRow A B q U p m}
    {ι : J.Inclusion} (L : ι.Enumeration (U.Ext p m)) (l : J.model.Y.endoClasses J.places)

theorem compare_targets (e f : U.Ext p m)
    (h : J.M.IsUnramifiedAt J.D q → BranchComparison q U (J.targetEntry e l) (J.targetEntry f l)) :
    BranchComparison q U (J.targetEntry e l) (J.targetEntry f l) := by
  by_cases hr : J.M.IsUnramifiedAt J.D q
  · exact h hr
  have hm : U.DatumRamified p m := by
    apply J.model.ramified.mpr
    refine ⟨J.model.point J.outside,?_⟩
    change ¬ J.M.IsUnramifiedAt J.D (J.model.embedding (J.model.point J.outside))
    rwa [J.model.at_point J.outside]
  exact .inactive (fun he => U.target_ramified p m e hm he.2)
    (fun hf => U.target_ramified p m f hm hf.2)

theorem outer_of_comparison (hw : L.HasWeights)
    (h : J.M.IsUnramifiedAt J.D q → ∀ u : ι.Outer, u ≠ 1 → ∀ e,
      BranchComparison q U (J.targetEntry e l) (J.targetEntry (L.translate u e) l)) :
    (L.outerGenerators hw).Transport l := by
  apply (L.outer_transport_iff hw l).mpr
  intro u hu e
  exact (compare_targets l e _ (fun hr => h hr u hu e)).exists_matching

end ArithmeticRow.Inclusion.Enumeration

namespace CoefficientCase.StableLevel

variable {p : A.ζ.Part A.V} {S : Finset (Place F)} {R : StableLevel A p S}

theorem StableValues.coordinate (V : R.StableValues q U) (i : R.L.Index)
    (k : (R.X.sub i).I.Stable) (hv : V.W.entry i k = some b) (h : BranchComparison q U a b) :
    R.Coordinate q a i k := ⟨V,b,BranchComparison.arithmetic q U,hv,h⟩

end CoefficientCase.StableLevel
end Langlands.Stabilization.Geometric
