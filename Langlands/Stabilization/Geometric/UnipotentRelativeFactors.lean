import Langlands.Stabilization.Geometric.UnipotentMeasuredPaths
import Langlands.Endoscopy.Global.FactorProduct

/-! # Relative transfer factors on the original set of places -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

open GeometricTests LeviMeasuredPlaces TransferRow TransferRow.OrbitMap

variable {F : Type} [Field F] [NumberField F] {A B C D E H : PlaceTests F}
    {a : A.Source} {b : B.Target} {c : C.Source} {d : D.Target}
    {e : E.Source} {h : H.Target}
    {M : PlaceMatching a b} {N : PlaceMatching c d} {Q : PlaceMatching e h}
    {V : Finset (Place F)}

/-- Retain the normalization at a base pair separately from the variation
of the factors at the local matching points. -/
structure Reference (N : PlaceMatching c d) (V : Finset (Place F)) where
  base : Place F → ℂˣ
  relative : ∀ v (z : (N.locus v).regular) (p : (C v).Index), (N.locus v).image z.val p → ℂˣ
  compare : ∀ v z p hp, (N.factors v).Δ z p = (relative v z p hp : ℂ) * (base v : ℂ)
  pairing : ℂˣ
  outside : ℂˣ
  product : (∏ v ∈ V, base v) = (pairing * outside)⁻¹

namespace Reference

variable {S : Setting F} {m : S.Datum} {Z : GlobalCentralTorus S.G}
    {R : Realization m} {ξ : Z.Character} {T : TransferSetup R ξ}
    {Y : TransferData T} {P : T.ProductFormula} {b₀ : T.BasePoint}

/-- Use only the adelic base point. No global extension of the varying
local matching pairs is required. -/
def ofNormalization (hn : Y.Normalization P b₀) (hV : S.IsAdmissible V) :
    Reference Y.matrix V where
  base v := Y.value v (b₀.atPlace v)
  relative v z p hp := P.relative v ⟨z,p,hp⟩ (b₀.atPlace v)
  compare v z p hp := congrArg Units.val (hn.compare v ⟨z,p,hp⟩)
  pairing := P.pairing b₀
  outside := ∏ᶠ v ∈ (V : Set (Place F))ᶜ, P.canonical v (b₀.atPlace v)
  product := by
    have he := hn.factorAt_eq V hV b₀ b₀.toAdelicPair
    have ha : P.absolute b₀ b₀.toAdelicPair = (P.pairing b₀)⁻¹ :=
      (hn.global b₀.toAdelicPair).symm.trans hn.base
    rw [ha] at he
    rw [mul_inv]
    exact he

def direct (ht : ∀ v (z : (N.locus v).regular) p, (N.locus v).image z.val p →
    (N.factors v).Δ z p = 1) : Reference N V where
  base _ := 1
  relative _ _ _ _ := 1
  compare v z p hp := by simp [ht v z p hp]
  pairing := 1
  outside := 1
  product := by simp

end Reference

section Local

variable {v : Place F} {z : (N.locus v).regular} {q : (M.locus v).regular}
    {J : OrbitMap N M v z q}

theorem MeasuredRow.factorLaw_relative (Y : MeasuredRow J)
    (L : Reference N V) (R : Reference M V) (t : ℂ) (u : ℂˣ)
    (hw : ∀ p hp, (A v).weight (J.lift p hp).1 (J.lift p hp).2 =
      (C v).weight p.1 p.2 * ((Y.chart p hp).root p.2.val * (Y.jac p hp : ℝ)))
    (hΔ : ∀ p hp, t * (L.relative v z p hp : ℂ) =
      (u : ℂ) * (R.relative v q (J.lift p hp) (J.image p hp) : ℂ)) :
    Y.FactorLaw (t * ((D v).weight z.val.1 z.val.2 : ℂ)) (u * L.base v / R.base v) := by
  refine Y.factorLaw_of_normalized _ _ hw ?_
  intro p hp
  rw [L.compare _ _ _ hp,R.compare _ _ _ (J.image p hp),← mul_assoc,hΔ]
  simp only [Units.val_mul,Units.val_div_eq_div_val]
  rw [mul_comm _ (R.base v : ℂ),← mul_assoc,div_mul_cancel₀ _ (R.base v).ne_zero]
  ac_rfl

def RowChange.relativeWeight (J : RowChange N M v z q) (L : Reference N V)
    (p : (C v).Index) (hp : (N.locus v).image z.val p) : ℂ :=
  J.t * ((L.relative v z p hp : ℂ) * J.k p)

theorem RowChange.weight_eq (J : RowChange N M v z q) (L : Reference N V)
    (p : (C v).Index) (hp : (N.locus v).image z.val p) :
    J.weight p = J.relativeWeight L p hp * (L.base v : ℂ) := by
  rw [weight,relativeWeight,L.compare v z p hp]
  ac_rfl

theorem MeasuredRow.relativeWeight_change (Y : MeasuredRow J) (L : Reference N V)
    (t : ℂ) (u : ℂˣ) (hk : Y.FactorLaw (t * ((D v).weight z.val.1 z.val.2 : ℂ)) u)
    (p : (C v).Index) (hp : (N.locus v).image z.val p)
    (hw : (A v).weight (J.lift p hp).1 (J.lift p hp).2 =
      (C v).weight p.1 p.2 * ((Y.chart p hp).root p.2.val * (Y.jac p hp : ℝ))) :
    (Y.change _ u hk).relativeWeight L p hp = t * (L.relative v z p hp : ℂ) := by
  simp only [RowChange.relativeWeight,change,Y.scale_one p hp hw,mul_one,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ((D v).weight_pos _ _).ne')]

end Local

theorem Ambient.prod_places (U : Ambient M V) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {Y : Type} [CommMonoid Y] (f : Place F → Y) :
    (∏ i, f (.inr (U.place i))) * (∏ w : InfinitePlace F, f (.inl w)) = ∏ v ∈ V, f v := by
  have hf : (∏ i, f (.inr (U.place i))) = ∏ i : {i : V // i.val.isRight}, f i.val.val :=
    Finset.prod_congr rfl fun i _ => congrArg f (U.atPlace i).symm
  have hi : (∏ w : InfinitePlace F, f (.inl w)) =
      ∏ i : {i : V // ¬ i.val.isRight}, f i.val.val :=
    Fintype.prod_equiv (archEquiv hV) _ _ fun _ => rfl
  rw [hf,hi,Fintype.prod_subtype_mul_prod_subtype (fun i : V => i.val.isRight) (fun i => f i.val)]
  exact Finset.prod_attach V f

namespace MeasuredDescent

variable {G : GlobalKGroup F} {W : GlobalCentralTorus G} {ζ : W.Character}
    {δ : ζ.RegularStableClass V} {K : ArchCompact W V} {frame : V → HaarFrame.{0}}
    {hζ : ζ.IsUnitary} {P : HaarFamily W V} {x y : G.Points V}
    {U : Ambient M V} {φ ψ : (P.measuredPlaces K frame hζ).fullSpace}
    {J : (P.measuredPlaces K frame hζ).JointTest φ}
    {J' : (P.measuredPlaces K frame hζ).JointTest ψ}
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    (L : MeasuredDescent P δ N U x hV J) (R : MeasuredDescent P δ Q U y hV J')

/-- Compare only relative factors locally. The product of the local
corrections accounts for the global pairings and the canonical tails. -/
theorem balanced_of_relative (l : Reference N V) (r : Reference Q V) (χ : Place F → ℂˣ)
    (hc : (∏ v ∈ V, χ v) = (l.pairing * l.outside) / (r.pairing * r.outside))
    (hf : ∀ i (p : (L.finiteChange i).Pair (R.finiteChange i)),
      (L.finiteChange i).relativeWeight l p.left p.hl =
        (R.finiteChange i).relativeWeight r p.right p.hr * (χ (.inr (U.place i)) : ℂ))
    (hi : ∀ w (s : (L.infiniteChange w).Pair (R.infiniteChange w)),
      (L.infiniteChange w).relativeWeight l s.left s.hl =
        (R.infiniteChange w).relativeWeight r s.right s.hr * (χ (.inl w) : ℂ)) :
    L.Balanced R := by
  intro p s
  have he : (∏ v ∈ V, χ v * l.base v) = ∏ v ∈ V, r.base v := by
    rw [Finset.prod_mul_distrib,hc,l.product,r.product,div_eq_mul_inv,mul_right_comm,
      mul_inv_cancel,one_mul]
  have he' := congrArg Units.val he
  simp only [Units.coe_prod,Units.val_mul] at he'
  let f := fun i => (R.finiteChange i).relativeWeight r (p i).right (p i).hr
  let g := fun w => (R.infiniteChange w).relativeWeight r (s w).right (s w).hr
  let t := fun v => (χ v : ℂ) * (l.base v : ℂ)
  have hlf : ∀ i, (L.finiteChange i).weight (p i).left = f i * t (.inr (U.place i)) := by
    intro i
    rw [RowChange.weight_eq _ l _ (p i).hl,hf i (p i),mul_assoc]
  have hli : ∀ w, (L.infiniteChange w).weight (s w).left = g w * t (.inl w) := by
    intro w
    rw [RowChange.weight_eq _ l _ (s w).hl,hi w (s w),mul_assoc]
  have hrf : ∀ i, (R.finiteChange i).weight (p i).right = f i * (r.base (.inr (U.place i)) : ℂ) :=
    fun i => RowChange.weight_eq _ r _ (p i).hr
  have hri : ∀ w, (R.infiniteChange w).weight (s w).right = g w * (r.base (.inl w) : ℂ) :=
    fun w => RowChange.weight_eq _ r _ (s w).hr
  simp only [hlf,hli,hrf,hri,Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm,U.prod_places hV t, mul_mul_mul_comm (∏ i, f i) (∏ i, (r.base (.inr (U.place i)) : ℂ)),
    U.prod_places hV (fun v => (r.base v : ℂ))]
  exact congrArg _ he'

end MeasuredDescent

end Langlands.Stabilization.Geometric.RegularOrbit
