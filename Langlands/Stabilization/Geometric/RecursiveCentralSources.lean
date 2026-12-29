import Langlands.Stabilization.Geometric.HeckeShiftRealization

/-! # Central source transport from the input bases and auxiliary images -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent GeometricRange

variable {F : Type u} [Field F] [NumberField F]

section Coordinates

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {S : Finset (Place F)} {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

theorem Descent.BasisTransport.inverse_ne (P : BasisTransport D D) {a : D.Γ} {d : D.ΔE}
    (h : D.inverse a d ≠ 0) : D.inverse (P.invariant a) (P.endoscopic d) ≠ 0 := by
  have hm := Finsupp.mem_support_iff.mpr h
  rw [DistributionBasis.inverse, Finsupp.support_embDomain] at hm
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hm
  have he : P.pull a.1 (D.A (P.part a.1) (P.gamma a.1 a.2)) = D.A a.1 a.2 := by
    apply Subtype.ext
    ext f
    exact (P.evaluate a.1 _ f).trans (P.ordinary a.1 a.2 f)
  apply Finsupp.mem_support_iff.mp
  rw [DistributionBasis.inverse,Finsupp.support_embDomain]
  refine Finset.mem_map.mpr ⟨P.delta a.1 j,Finsupp.mem_support_iff.mpr ?_,rfl⟩
  change (D.B (P.part a.1)).repr (D.A (P.part a.1) (P.gamma a.1 a.2)) (P.delta a.1 j) ≠ 0
  rw [← P.repr_B,he]
  exact Finsupp.mem_support_iff.mp hj

end Coordinates

namespace CoefficientSystem

variable (M : CoefficientSystem.{u,v,w,r} F)

/-- Input compatibility of the bounded translations, without any condition
on the recursively computed sets of elliptic labels. -/
structure CentralActions where
  hecke : ∀ i : ↥M.settings, i.val.T.IsHecke
  Q : ∀ i : ↥M.settings, GlobalCentre i.val.G
  shift : ∀ i, (Q i).boundedOutside i.val.V → BasisTransport i.val.D i.val.D
  part : ∀ i t p, (shift i t).part p = (Q i).translatePart t p
  test : ∀ i t f, (shift i t).test ((Q i).translateTest i.val.T ((hecke i).translation (Q i)) t f) = f
  orbital : ∀ i t c, (shift i t).invariant (i.val.D.orbital c) =
    i.val.D.orbital ((Q i).translateOrbital t c)
  invariant : ∀ i t (a : i.val.D.Γ),
    M.invariant i elliptic ((shift i t).invariant a).1 ((shift i t).invariant a).2 =
      M.invariant i elliptic a.1 a.2
  transfer : ∀ i t e, ∃ s, ∀ x : ↥((M.transfers i).aux e).basis.Δ,
    ((M.transfers i).aux e).image ((shift (M.next i e) s).onStable x) =
      Option.map (shift i t).endoscopic (((M.transfers i).aux e).image x) ∧
    (((M.transfers i).aux e).basis.admissibleΔE ((shift (M.next i e) s).onStable x).val ↔
      ((M.transfers i).aux e).basis.admissibleΔE x.val)

namespace CentralActions

variable {M} (U : M.CentralActions)

def shifts : M.EllipticShifts where
  shifts i := Set.range (U.shift i)
  invariant i _ h := by obtain ⟨t,rfl⟩ := h; exact U.invariant i t
  transfer i _ h e := by
    obtain ⟨t,rfl⟩ := h
    obtain ⟨s,hs⟩ := U.transfer i t e
    exact ⟨_,⟨s,rfl⟩,hs⟩

theorem realizes (i : ↥M.settings) : U.shifts.Realizes i ((U.hecke i).translation (U.Q i)) :=
  fun z => ⟨_,⟨Quotient.out z,rfl⟩,fun p _ => U.part i _ p,U.test i _⟩

theorem ordinary (i : ↥M.settings) (t : (U.Q i).boundedOutside i.val.V) :
    Set.MapsTo (U.shift i t).invariant i.val.D.Γell i.val.D.Γell := by
  rintro _ ⟨c,hc,rfl⟩
  exact ⟨_,(U.Q i).translate_globalElliptic t hc,(U.orbital i t c).symm⟩

variable {b : ∀ i, M.Lower i} (hb : M.IsSolution b)
include hb

/-- Elliptic membership is transported before testing coefficients for
nonvanishing and before restricting to admissible labels. -/
theorem extended (i : ↥M.settings) : ∀ t,
    Set.MapsTo (U.shift i t).endoscopic (M.families i (b i)).ΔEell (M.families i (b i)).ΔEell := by
  apply (measure fun j : ↥M.settings => j.val.G.inductionRank).wf.induction i
  intro j ih t d hd
  rcases hd with ⟨a,ha,had⟩ | ⟨⟨e,x⟩,hx,he⟩
  · exact Or.inl ⟨_, U.ordinary j t ha,(U.shift j t).inverse_ne had⟩
  obtain ⟨s,hs⟩ := U.transfer j t e
  let L := U.shift (M.next j e) s
  refine Or.inr ⟨⟨e,L.onStable x⟩,(hb j e _).1.mpr ?_,?_⟩
  · have hx' := (hb j e x).1.mp hx
    exact ⟨ih (M.next j e) ((coefficientInduction M).1 j e) s hx'.1,(L.onStable x).property⟩
  · exact (hs x).1.trans (congrArg (Option.map (U.shift j t).endoscopic) he)

theorem proper (i : ↥M.settings) (t : (U.Q i).boundedOutside i.val.V)
    {x : (M.transfers i).Pair} (hx : x ∈ (M.families i (b i)).lowerEll)
    {d : i.val.D.ΔE} (hd : ((M.transfers i).aux x.1).image x.2 = some d) :
    ∃ y ∈ (M.families i (b i)).lowerEll,
      ((M.transfers i).aux y.1).image y.2 = some ((U.shift i t).endoscopic d) := by
  obtain ⟨e,x⟩ := x
  obtain ⟨s,hs⟩ := U.transfer i t e
  let L := U.shift (M.next i e) s
  have hx' := (hb i e x).1.mp hx
  exact ⟨⟨e,L.onStable x⟩,(hb i e _).1.mpr
    ⟨U.extended hb _ s hx'.1,(L.onStable x).property⟩,
    (hs x).1.trans (congrArg (Option.map (U.shift i t).endoscopic) hd)⟩

/-- Proper-source compatibility on matched tests follows by evaluating
the two image equations at the shifted tests. -/
theorem sources (i : ↥M.settings) (h : (M.transfers i).Matches) :
    (M.families i (b i)).CentralSources (U.Q i) ((U.hecke i).translation (U.Q i)) where
  orbital z c _ := by
    refine ⟨1, fun f => ?_⟩
    rw [one_mul,← U.orbital]
    have ho := (U.shift i (Quotient.out z)).ordinary (i.val.D.orbital c).1
      (i.val.D.orbital c).2 ((U.Q i).translateTest i.val.T ((U.hecke i).translation (U.Q i))
        (Quotient.out z) f)
    rw [U.test] at ho
    exact ho
  proper t x hx d hd _ := by
    obtain ⟨y,hy,he⟩ := U.proper hb i t hx hd
    refine ⟨y,hy,1,?_,?_⟩
    · intro a ha
      obtain rfl := Option.some.inj (ha.symm.trans he)
      exact U.part i t d.1
    · intro f g g' hg hg'
      have hx' := (h x.1).2 _ _ hg' x.2
      have hy' := (h y.1).2 _ _ hg y.2
      change ((M.transfers i).aux x.1).image x.2 = some d at hd
      rw [hd] at hx'
      rw [he] at hy'
      have hu := (U.shift i t).extended d.1 d.2
        ((U.Q i).translateTest i.val.T ((U.hecke i).translation (U.Q i)) t f)
      rw [U.test] at hu
      rw [one_mul]
      exact (hx'.trans hu.symm).trans hy'.symm

end CentralActions

namespace Resolved

variable {M} (X : M.Resolved) (U : M.CentralActions) {A : CoefficientCase.{u,v,w,r} F}

abbrev actionIndex (ha : A ∈ X.cases) : ↥M.settings := ⟨A.setting,X.setting_mem ha⟩

/-- Additional inputs on each case after specifying the action on the
coefficient system. The centre is taken from its underlying setting. -/
structure CaseInputs (ha : A ∈ X.cases) where
  unramified : A.ζ.TrivialOnBoundedOutside A.V
  normalization : A.G.toMultipleGroup.IsQuasiSplit → A.D.RegularNormalization
  basis : A.G.toMultipleGroup.IsQuasiSplit → A.D.RegularStableBasis
  transfer : A.C.proper.Matches
  quotient : QuotientInputs (U.Q (X.actionIndex ha)) A.C

variable {X U} {ha : A ∈ X.cases}

def CaseInputs.shifts (J : X.CaseInputs U ha) : X.ShiftInputs U.shifts ha where
  hecke := U.hecke (X.actionIndex ha)
  Q := U.Q (X.actionIndex ha)
  unramified := J.unramified
  normalization := J.normalization
  basis := J.basis
  realizes := U.realizes (X.actionIndex ha)
  sources := by
    have hm := J.transfer
    rw [← X.families_eq ha] at hm ⊢
    exact U.sources X.solves (X.actionIndex ha) hm
  transfer := J.transfer
  quotient := J.quotient

end Resolved
end CoefficientSystem
end Langlands.Stabilization.Geometric
