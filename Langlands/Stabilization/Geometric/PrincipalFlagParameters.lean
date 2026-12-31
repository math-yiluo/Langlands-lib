import Langlands.Stabilization.Geometric.ArithmeticBranchTransport
import Langlands.Stabilization.Geometric.AddedCoordinateTests

/-! # Stable parameters and the ordinary term at a flag -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

namespace Langlands.Stabilization.Geometric

open CoefficientCase UnramifiedLeviSystem

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {U : UnramifiedLeviSystem.{0,0,0}}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved} {R : StableLevel A p S}
    {a : U.StableEntry} {ha : U.QuasiSplit a.1}

namespace CoefficientCase.StableLevel

namespace PrincipalTest

/-- A pointwise comparison of the normalized transfer factors supplies
the entire measured test comparison at the principal datum. -/
def of_factors (i : WithTop R.L.Index) (k : (R.X.atLevi i).I.Stable)
    (J : ArithmeticRow A (R.L.groupAt i) q U a.1 (U.trivial a.1 ha))
    (hg : J.D.datum.group = J.M.L.group) (hs : J.D.datum.s = 1)
    (l : J.model.Y.endoClasses J.places)
    (hl : J.model.toDatum l = U.trivialClasses a.1 ha a.2)
    (e : J.model.Y.classes J.places ≃ (R.L.groupAt i).Z.unramifiedClasses (R.L.groupAt i).V S)
    (Z : (R.X.atLevi i).Measures)
    (hf : ∀ x, J.model.Y.transferFactor _ l x = (R.X.atLevi i).I.transferRow k (e x))
    (ho : ∀ x, J.model.Y.weighted J.model.top J.places x = R.orbitalAt i (e x)) :
    R.PrincipalTest q a ha i k where
  J := J
  group := hg
  identity := hs
  l := l
  label := hl
  e := e
  tests := Z.of_row k l e (by
    ext t
    obtain ⟨x,rfl⟩ := e.surjective t
    exact (hf x).symm.trans (Finsupp.embDomain_apply_self e.toEmbedding
      (J.model.Y.transferVector l) x).symm)
  orbital := ho

/-- The whole group needs only an injective list of extension marks.
The principal index exists, so surjectivity of the inclusion also gives
completeness of that list. -/
theorem top_of_marks {k : R.X.full.I.Stable}
    (h : U.QuasiSplit a.1 ∧ U.Unramified a.1) (T : R.PrincipalTest q a h.1 ⊤ k)
    (ι : T.J.Inclusion) (ho : Function.Surjective ι.map)
    (d : U.Ext a.1 (U.trivial a.1 h.1) → T.J.AmbientDatum)
    (hd : ∀ e, ι.IsExtension (d e))
    (hi : Function.Injective (fun e => T.J.ambientMark (d e))) :
    R.AtAdded q a ⊤ k := by
  have := ι.subsingleton_of_centralImage (ι.centralImage_of_onto ho)
  apply T.atTop h ι ho
  refine ⟨d,hd,hi,?_⟩
  intro t ht
  let e := U.self a.1 h.1
  exact ⟨e,congrArg Subtype.val (Subsingleton.elim
    (⟨_,d e,hd e,rfl⟩ : ι.Extension) ⟨_,t,ht,rfl⟩)⟩

variable {i : R.L.Index} {k : (R.X.sub i).I.Stable} (T : R.PrincipalTest q a ha i k)
    (P : X.RawFamilies) (h : R.Members X) (hc : ConjugacyMeasureStatement.{0})

/-- Reindex the actual supports before taking the stable correction. -/
def ordinary : OrdinaryRow q a ha ((R.X.sub i).boundedRow (R.X.r i) k) where
  M := T.J.model.singletonModel T.J.outside T.J.fundamental
  place := T.J.model.embedding
  v := T.J.model.point T.J.outside
  at_q := T.J.model.at_point T.J.outside
  single := T.J.model.singleton T.J.outside
  element := T.l
  label := T.label
  support := {
    index := T.e.subtypeEquiv fun t => by
      change t ∈ (T.J.model.Y.transferFactor_finite T.J.places T.l).toFinset ↔
        T.e t ∈ ((R.X.sub i).I.transferRow k).support
      rw [Set.Finite.mem_toFinset,Function.mem_support,Finsupp.mem_support_iff]
      exact not_congr (congrArg (· = 0) (T.tests.factor P (h.sub i) hc t)).to_iff
    factor := fun t => T.tests.factor P (h.sub i) hc t.val
    orbital := fun t => T.orbital t.val }

end PrincipalTest

/-- The stable weights use the recursively defined function on the
parameter domain and vanish outside it. Only active entries need an
ordinary comparison at the principal datum. -/
structure StableValues (R : StableLevel A p S) (q : FinitePlace F)
    (U : UnramifiedLeviSystem.{0,0,0}) where
  W : R.X.StableParameters U
  value : ∀ i k, R.s i k = (W.entry i k).elim 0 (fun b => U.stableFunction b.1 b.2)
  principal : ∀ i k b, W.entry i k = some b →
    ∀ hb : U.QuasiSplit b.1 ∧ U.Unramified b.1, Nonempty (R.PrincipalTest q b hb.1 i k)

variable (P : X.RawFamilies) (h : R.Members X) (hc : ConjugacyMeasureStatement.{0})

include P h hc in
theorem StableValues.integral (V : R.StableValues q U) : R.s = V.W.integral := by
  funext i k
  rw [V.value,OrbitalLevis.Level.StableParameters.integral]
  cases he : V.W.entry i k with
  | none => rfl
  | some b =>
    apply stable_eq_corrected q b
    intro hb
    obtain ⟨T⟩ := V.principal i k b he hb
    exact ⟨T.ordinary P h hc⟩

def Coordinate (R : StableLevel A p S) (q : FinitePlace F) (a : U.StableEntry) :
    ∀ i, (R.X.atLevi i).I.Stable → Prop :=
  WithTop.recTopCoe
    (fun k => ∃ (ha : U.QuasiSplit a.1 ∧ U.Unramified a.1) (T : R.PrincipalTest q a ha.1 ⊤ k)
      (ι : T.J.Inclusion), Function.Surjective ι.map ∧
      ∃ d : U.Ext a.1 (U.trivial a.1 ha.1) → T.J.AmbientDatum,
        (∀ e, ι.IsExtension (d e)) ∧ Function.Injective (fun e => T.J.ambientMark (d e)))
    (fun i k => ∃ (V : R.StableValues q U) (b : U.StableEntry) (T : ArithmeticMatching q U),
      V.W.entry i k = some b ∧ T.rel a b)

include P h hc in
theorem atAdded_of_coordinate (i : WithTop R.L.Index) (k : (R.X.atLevi i).I.Stable)
    (hk : R.Coordinate q a i k) : R.AtAdded q a i k := by
  induction i using WithTop.recTopCoe with
  | top =>
    obtain ⟨h,T,ι,ho,d,hd,hi⟩ := hk
    exact T.top_of_marks h ι ho d hd hi
  | coe i =>
    obtain ⟨V,b,T,he,ht⟩ := hk
    exact atAdded_of_arithmetic i k V.W (V.integral P h hc) he T ht (V.principal i k b he)

end CoefficientCase.StableLevel

namespace StableLeviLabel.OriginalTest

variable {V W : Finset (Place F)} {d : StableLeviLabel.{0,0,0,0} F S}
    (t : d.OriginalTest V) (e : V = W)

def addedEquiv : t.data.Y.I.Stable ≃ (t.move e).data.Y.I.Stable := by
  subst W
  exact Equiv.refl _

theorem predicate_iff (u : t.data.Y.I.Stable → Prop) (k : t.data.Y.I.Stable) :
    t.movePredicate e u (t.addedEquiv e k) ↔ u k := by
  subst W
  rfl

end StableLeviLabel.OriginalTest

namespace CoefficientCase.IdentityAuxiliaries.Sources

variable {H : A.IdentityAuxiliaries p} {K : ∀ e, StableLevel (H.aux e) (H.q e) S}
    (ht : H.TestLaws R K) (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)

/-- Supply the index in its native Levi space and compare it to the
reference using the corresponding index in the common place convention. -/
def FlagCoordinate (q : FinitePlace F) (a : U.StableEntry) :
    ∀ (z : H.FlagPosition R K) (h : FlagData X z) (j : (flagBlock z h).Index),
      (((presentations ht hs z h).data j).Y.I.Stable → Prop) → Prop
  | .inl ⟨e,i⟩, h, j, r => by
    let t := ((K e).X.atLevi i).originalTest h.rows (StableLevel.tensor_at (ht.stable e) i)
      h.quasi ((K e).partAt_unipotent i) j 0
    exact ∃ k, (K e).Coordinate q a i k ∧ r (t.addedEquiv ((K e).places_at i) k)
  | .inr i, h, j, r => by
    let t := (R.X.atLevi i).originalTest h.1.rows (StableLevel.tensor_at (hs h.2) i)
      h.1.quasi (R.partAt_unipotent i) j 0
    exact ∃ k, R.Coordinate q a i k ∧ r (t.addedEquiv (R.places_at i) k)

theorem entry_of_coordinate (P : X.RawFamilies) (h : R.Members X) (u : ∀ e, (K e).Members X)
    (hc : ConjugacyMeasureStatement.{0}) (z : H.FlagPosition R K) (d : FlagData X z)
    (j : (flagBlock z d).Index) (r : ((presentations ht hs z d).data j).Y.I.Stable → Prop)
    (f : FlagCoordinate ht hs q a z d j r) : ∃ k, r k ∧ FlagEntry ht hs q a z d j k := by
  rcases z with ⟨e,i⟩ | i
  · obtain ⟨k,hk,hr⟩ := f
    let t := ((K e).X.atLevi i).originalTest d.rows (StableLevel.tensor_at (ht.stable e) i)
      d.quasi ((K e).partAt_unipotent i) j 0
    exact ⟨_,hr,(t.predicate_iff _ ((K e).AtAdded q a i) k).mpr
      (StableLevel.atAdded_of_coordinate P (u e) hc i k hk)⟩
  · obtain ⟨k,hk,hr⟩ := f
    let t := (R.X.atLevi i).originalTest d.1.rows (StableLevel.tensor_at (hs d.2) i)
      d.1.quasi (R.partAt_unipotent i) j 0
    exact ⟨_,hr,(t.predicate_iff _ (R.AtAdded q a i) k).mpr
      (StableLevel.atAdded_of_coordinate P h hc i k hk)⟩

end CoefficientCase.IdentityAuxiliaries.Sources
end Langlands.Stabilization.Geometric
