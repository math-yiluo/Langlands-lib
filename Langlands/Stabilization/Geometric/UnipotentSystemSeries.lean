import Langlands.Stabilization.Geometric.UnipotentSystemExpansion
import Langlands.Stabilization.Geometric.UnipotentRawLifts

/-! # Selecting the rational series for a coefficient system -/

noncomputable section

open Filter Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}
    {G : GlobalKGroup F} {A : CoefficientCase.{u,v,w,r} F}

namespace GlobalKGroup

/-- A product of conjugators at the individual places conjugates the two
rational points on their original component. -/
theorem rationalClassAt_eq (G : GlobalKGroup F) (i : G.Index) (x y : (G.component i).points)
    (h : ∀ v : S, G.rationalClassAt {v.val} i x = G.rationalClassAt {v.val} i y) :
    G.rationalClassAt S i x = G.rationalClassAt S i y := by
  have hv (v : S) : IsConj (G.rationalAt {v.val} i x) (G.rationalAt {v.val} i y) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (eq_of_heq (Sigma.mk.inj (h v)).2)
  choose g hg using fun v => isConj_iff.mp (hv v)
  apply congrArg (Sigma.mk i)
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  refine isConj_iff.mpr ⟨fun v => g v ⟨v.val, Finset.mem_singleton_self _⟩, ?_⟩
  funext v
  exact congrFun (hg v) ⟨v.val, Finset.mem_singleton_self _⟩

/-- No density or simultaneous realization of tuples of local classes is required. -/
theorem finite_rationalUnipotentLabels (G : GlobalKGroup F)
    (hf : ∀ v ∈ S, (G.rationalUnipotentLabels {v}).Finite) :
    (G.rationalUnipotentLabels S).Finite := by
  let B := ↥(G.rationalUnipotentLabels S)
  choose i x hx he using fun b : B => b.property
  let code (b : B) : G.Index × (∀ v : S, ↥(G.rationalUnipotentLabels {v.val})) :=
    ⟨i b, fun v => ⟨G.rationalClassAt {v.val} (i b) (x b), i b, x b, hx b, rfl⟩⟩
  let : Finite G.Index := G.finite
  let : ∀ v : S, Finite ↥(G.rationalUnipotentLabels {v.val}) := fun v => (hf _ v.property).to_subtype
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro b c h
  have hh (v : S) := congrArg Subtype.val (congrFun (congrArg Prod.snd h) v)
  have aux (i j : G.Index) (u : (G.component i).points) (t : (G.component j).points)
      (hij : i = j) (h' : ∀ v : S, G.rationalClassAt {v.val} i u = G.rationalClassAt {v.val} j t) :
      G.rationalClassAt S i u = G.rationalClassAt S j t := by
    subst j
    exact G.rationalClassAt_eq i u t h'
  exact Subtype.ext ((he b).trans ((aux (i b) (i c) (x b) (x c) (congrArg Prod.fst h) hh).trans
    (he c).symm))

end GlobalKGroup

namespace UnipotentSeries

/-- A raw coefficient family before choosing any representatives for its
unipotent part. The kernel presentation is retained in the constructor. -/
inductive RawSource : ∀ {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T},
    CoefficientFamilies.{u,v,w,r} D → (∀ i, Levels (G.component i).G) → RawInvariant ζ S → Prop
  | kernel {Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
      {χ : q.globalKernel.Character} {T : GeometricTests χ S} {D : DistributionBasis χ S T}
      {C : CoefficientFamilies.{u,v,w,r} D} {K : ∀ i, Levels (G.component i).G}
      {a : RawInvariant χ S}
      (arch : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
      (good : ∀ i, HyperspecialOutside S (K i))
      (levels : ∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v)
      (bounded : χ.TrivialOnBoundedOutside S)
      (projection : ∀ e ∈ D.ΓellUnip, D.admissibleΓ e → a.Projection C e K) :
      RawSource C K a

/-- Select lifts without assuming orbital ratios in addition to the raw projection. -/
theorem RawSource.exists_series {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {C : CoefficientFamilies.{u,v,w,r} D}
    {K : ∀ i, Levels (G.component i).G} {a : RawInvariant ζ S} (ha : RawSource C K a)
    (hl : UnipotentRawLiftsStatement.{u,v,w,r,u}) (hc : C.EllipticInputs)
    (hf : ∀ v, (G.rationalUnipotentLabels {v}).Finite) :
    ∃ U : UnipotentSeries D ↥(G.rationalUnipotentLabels S),
      U.K = K ∧ U.raw = a ∧ U.labels = Equiv.refl _ ∧ U.FromInvariant C := by
  let := (G.finite_rationalUnipotentLabels (S := S) (fun v _ => hf v)).fintype
  cases ha with
  | @kernel Q q χ T D C K a arch good levels bounded projection =>
    have hfin (v : FinitePlace F) (_ : Sum.inr v ∉ S) := hf (Sum.inr v)
    obtain ⟨P, hP, _⟩ := (hl K arch good levels hfin q D a C bounded hc projection).2 (Equiv.refl _)
    let U : UnipotentSeries D ↥(G.rationalUnipotentLabels S) :=
      ⟨K, good, a, P, fun x => (hP x).1, Equiv.refl _, fun x => (hP x).2.2⟩
    exact ⟨U, rfl, rfl, rfl, .kernel arch levels hfin projection⟩

end UnipotentSeries

namespace CoefficientSystem.Resolved

open UnipotentSeries

variable {C : CoefficientSystem.{u,v,w,r} F} (X : C.Resolved)

/-- The invariant input on each case of the recursion. -/
structure RawFamilies where
  K : ∀ {A}, A ∈ X.cases → ∀ i, Levels (A.G.component i).G
  a : ∀ {A}, A ∈ X.cases → RawInvariant A.ζ A.V
  source : ∀ {A} (ha : A ∈ X.cases), RawSource A.C (K ha) (a ha)
  finite : ∀ {A}, A ∈ X.cases → ∀ v, (A.G.rationalUnipotentLabels {v}).Finite

namespace RawFamilies

variable {X} (H : X.RawFamilies) (hl : UnipotentRawLiftsStatement.{u,v,w,r,u})

/-- Reuse the same choice whenever the same case occurs. -/
def series (ha : A ∈ X.cases) : UnipotentSeries A.D ↥(A.G.rationalUnipotentLabels A.V) :=
  ((H.source ha).exists_series hl (X.elliptic ha) (H.finite ha)).choose

theorem selected (ha : A ∈ X.cases) :
    (H.series hl ha).K = H.K ha ∧ (H.series hl ha).raw = H.a ha ∧
      (H.series hl ha).labels = Equiv.refl _ ∧ (H.series hl ha).FromInvariant A.C :=
  ((H.source ha).exists_series hl (X.elliptic ha) (H.finite ha)).choose_spec

variable [DecidableEq (Place F)] (hf : UnipotentFactorizationStatement.{u,v,w,r,u})
    (hr : UnipotentRestrictionStatement.{u,v,w,r,u,u})

def pair (ha : A ∈ X.cases) {Y : A.Enlargement S} (hy : Y.atLevel ∈ X.cases)
    (z : ↥(A.G.rationalUnipotentLabels S) → ℂˣ) : Pair Y where
  B := ↥(A.G.rationalUnipotentLabels A.V)
  C := ↥(A.G.rationalUnipotentLabels S)
  small := (A.G.finite_rationalUnipotentLabels (fun v _ => H.finite ha v)).fintype
  large := (A.G.finite_rationalUnipotentLabels (fun v _ => H.finite ha v)).fintype
  P := H.series hl ha
  Q := H.series hl hy
  R := by
    letI := (A.G.finite_rationalUnipotentLabels (S := A.V) (fun v _ => H.finite ha v)).fintype
    exact UnipotentSeries.restrict Y _ _ hf hr
  z := z

variable {L : X.LeviData A} {Y : L.L.Level S}
    (ha : A ∈ X.cases) (full : X.ProductBasis Y.full) (sub : ∀ i, X.ProductBasis (Y.sub i))
    (z : ∀ M, ↥((L.L.groupAt M).G.rationalUnipotentLabels S) → ℂˣ)

/-- Build all finite series for the two distributions on the Levi interval. -/
def pairs : ∀ M, Pair (Y.atLevi M) :=
  WithTop.recTopCoe (H.pair hl hf hr ha full.member (z ⊤))
    (fun i => H.pair hl hf hr (L.member i) (sub i).member (z ↑i))

theorem projections :
    ((H.pairs hl hf hr ha full sub z ⊤).P.FromInvariant A.C) ∧
    ∀ M, (H.pairs hl hf hr ha full sub z M).Q.FromInvariant (Y.atLevi M).C :=
  ⟨(H.selected hl ha).2.2.2,
    WithTop.recTopCoe (H.selected hl full.member).2.2.2
      (fun i => (H.selected hl (sub i).member).2.2.2)⟩

end RawFamilies
end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
