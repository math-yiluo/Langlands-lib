import Langlands.Endoscopy.Global.AdelicTransfer
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic

/-! # Absolute and finite products of normalized transfer factors -/

noncomputable section

open Langlands.Global Langlands.Stabilization.Geometric Function
open scoped Classical

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}

namespace TransferSetup

variable (T : TransferSetup R ζ)

/-- A matching pair at a place, retaining the local component of the source. -/
structure Pair (v : Place F) where
  q : (T.locus v).regular
  p : (T.source v).Index
  image : (T.locus v).image q.val p

/-- A matching pair on the adelic groups. The strongly regular indices are required
to be the actual localizations of these two points. -/
structure AdelicPair where
  i : S.G.Index
  γ : AdelicGroupPoints F (S.G.component i).G
  δ : AdelicGroupPoints F T.aux.group.G
  atPlace : ∀ v, T.Pair v
  source : ∀ v, ∃ h, (atPlace v).p =
    ⟨(S.G.localization v).index i, ⟨((S.G.localization v).component i).atPlace γ, h⟩⟩
  target : ∀ v, (atPlace v).q.val.2.val =
    ((T.aux.H.localization v).component T.aux.index).atPlace δ

/-- The auxiliary point of a base pair is rational. -/
structure BasePoint extends T.AdelicPair where
  rational : ∃ z, δ = AdelicGroupPoints.rational F T.aux.group.G z

/-- Inputs for (4.1)–(4.4). The relative factors are given on matching pairs.
`pairing` gives the global Tate–Nakayama values and `canonical` the hyperspecial
factors off the ramified set. Only the indicated scalar identities are used. -/
structure ProductFormula where
  relative : ∀ v, T.Pair v → T.Pair v → ℂˣ
  cocycle : ∀ v x y z, relative v x z = relative v x y * relative v y z
  finite : ∀ (x : T.AdelicPair) (b : T.BasePoint),
    HasFiniteMulSupport (fun v => relative v (x.atPlace v) (b.atPlace v))
  pairing : T.BasePoint → ℂˣ
  formula : ∀ b c, (∏ᶠ v, relative v (c.atPlace v) (b.atPlace v)) = pairing b / pairing c
  canonical : ∀ v, T.Pair v → ℂˣ
  hyperspecial : ∀ p : FinitePlace F, Sum.inr p ∉ S.ramified → (T.source (.inr p)).Hyperspecial
  canonical_relative : ∀ v ∉ S.ramified, ∀ x y,
    canonical v x = relative v x y * canonical v y
  canonical_finite : ∀ x : T.AdelicPair,
    (S.ramifiedᶜ ∩ mulSupport (fun v => canonical v (x.atPlace v))).Finite

namespace ProductFormula

variable {T} (P : T.ProductFormula)

/-- Absolute global factor of a matching adelic pair with the specified base point. -/
def absolute (b : T.BasePoint) (x : T.AdelicPair) : ℂˣ :=
  (∏ᶠ v, P.relative v (x.atPlace v) (b.atPlace v)) * (P.pairing b)⁻¹

theorem independent (b c : T.BasePoint) (x : T.AdelicPair) :
    P.absolute b x = P.absolute c x := by
  unfold absolute
  have e : (∏ᶠ v, P.relative v (x.atPlace v) (b.atPlace v)) =
      (∏ᶠ v, P.relative v (x.atPlace v) (c.atPlace v)) * (P.pairing b / P.pairing c) := by
    rw [← P.formula, ← finprod_mul_distrib (P.finite x c) (P.finite c.toAdelicPair b)]
    exact finprod_congr fun v => P.cocycle v _ _ _
  rw [e, div_eq_mul_inv]
  rw [mul_comm (P.pairing b), ← mul_assoc, mul_inv_cancel_right]

end ProductFormula
end TransferSetup

namespace TransferData

variable {T : TransferSetup R ζ} (D : TransferData T)

/-- The factor actually used by the local rows, restricted to its nonzero locus. -/
def value (v : Place F) (x : T.Pair v) : ℂˣ :=
  Units.mk0 ((D.factors v).Δ x.q x.p) (((D.factors v).support x.q x.p).mpr x.image)

/-- The local comparison law, the choices at the good places and the single
scalar constraint on the remaining choices, as in (4.2)–(4.3). -/
structure Normalization (P : T.ProductFormula) (b : T.BasePoint) : Prop where
  compare : ∀ v x, D.value v x = P.relative v x (b.atPlace v) * D.value v (b.atPlace v)
  unramified : ∀ v ∉ S.ramified, D.value v (b.atPlace v) = P.canonical v (b.atPlace v)
  ramified : (∏ᶠ v ∈ S.ramified, D.value v (b.atPlace v)) =
    (P.pairing b)⁻¹ * (∏ᶠ v ∈ S.ramifiedᶜ, P.canonical v (b.atPlace v))⁻¹

/-- Product of the normalized coefficients on a finite set of places. -/
def factorAt (V : Finset (Place F)) (x : ∀ v, T.Pair v) : ℂˣ :=
  ∏ v ∈ V, D.value v (x v)

private theorem split_product {X : Type} {f : X → ℂˣ} (hf : HasFiniteMulSupport f)
    (U : Set X) : (∏ᶠ v ∈ U, f v) * (∏ᶠ v ∈ Uᶜ, f v) = ∏ᶠ v, f v := by
  have e := finprod_mem_inter_mul_sdiff' (f := f) (s := Set.univ) U
    (by rw [Set.univ_inter]; exact hf)
  have hc : (Set.univ \ U) = Uᶜ := by ext x; simp
  simpa only [Set.univ_inter, hc, finprod_mem_univ] using e

namespace Normalization

variable {D} {P : T.ProductFormula} {b : T.BasePoint} (h : D.Normalization P b)

include h

theorem value_eq_canonical {v : Place F} (hv : v ∉ S.ramified) (x : T.Pair v) :
    D.value v x = P.canonical v x := by
  rw [h.compare, h.unramified v hv, ← P.canonical_relative v hv]

theorem finite (x : T.AdelicPair) : HasFiniteMulSupport (fun v => D.value v (x.atPlace v)) := by
  have hr : S.ramified.Finite := D.exceptional.finite_toSet.subset D.good.admissible
  apply (hr.union (P.canonical_finite x)).subset
  intro v hv
  by_cases e : v ∈ S.ramified
  · exact Or.inl e
  · exact Or.inr ⟨e, fun he => hv ((h.value_eq_canonical e _).trans he)⟩

theorem base : (∏ᶠ v, D.value v (b.atPlace v)) = (P.pairing b)⁻¹ := by
  rw [← split_product (h.finite b.toAdelicPair) S.ramified, h.ramified]
  have e : (∏ᶠ v ∈ S.ramifiedᶜ, D.value v (b.atPlace v)) =
      ∏ᶠ v ∈ S.ramifiedᶜ, P.canonical v (b.atPlace v) :=
    finprod_mem_congr rfl fun v hv => h.unramified v hv
  rw [e, inv_mul_cancel_right]

theorem global (x : T.AdelicPair) : (∏ᶠ v, D.value v (x.atPlace v)) = P.absolute b x := by
  unfold TransferSetup.ProductFormula.absolute
  rw [← h.base, ← finprod_mul_distrib (P.finite x b) (h.finite b.toAdelicPair)]
  exact finprod_congr fun v => h.compare v _

/-- Arthur's finite factor is the absolute global one divided by the canonical
factors away from the chosen finite set, with any rational base point. -/
theorem factorAt_eq (V : Finset (Place F)) (hV : S.IsAdmissible V)
    (c : T.BasePoint) (x : T.AdelicPair) :
    D.factorAt V x.atPlace = P.absolute c x *
      (∏ᶠ v ∈ (V : Set (Place F))ᶜ, P.canonical v (x.atPlace v))⁻¹ := by
  have e : (∏ᶠ v ∈ (V : Set (Place F))ᶜ, D.value v (x.atPlace v)) =
      ∏ᶠ v ∈ (V : Set (Place F))ᶜ, P.canonical v (x.atPlace v) :=
    finprod_mem_congr rfl fun v hv => h.value_eq_canonical (fun hr => hv (hV hr)) _
  rw [P.independent c b, ← h.global, ← split_product (h.finite x) V,
    finprod_mem_coe_finset, e, mul_inv_cancel_right]
  rfl

end Normalization
end TransferData
end Langlands.Endoscopy.Global
