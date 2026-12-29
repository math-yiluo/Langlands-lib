import Langlands.Stabilization.Geometric.OrdinaryPairClasses
import Langlands.Stabilization.Geometric.CoefficientTransportProof
import Langlands.Stabilization.Geometric.OrdinaryLeviWeightsProof
import Langlands.Stabilization.Geometric.CoefficientRecursionProof

/-! # Descent of ordinary stable summands to Levi pair classes -/

noncomputable section

open Langlands.Global Function
open scoped Classical

namespace Langlands.Stabilization.Geometric

namespace OrdinaryPairClasses

private theorem sum_image {I J : Type} (m : I → J) (hm : Injective m)
    (a : I → ℂ) (b : J → ℂ) (he : ∀ i, a i = b (m i))
    (hz : ∀ j, j ∉ Set.range m → b j = 0) :
    ((support a).Finite ↔ (support b).Finite) ∧ (∑ᶠ i, a i) = ∑ᶠ j, b j := by
  have hr : support b ⊆ Set.range m := by
    intro j hj
    by_contra hn
    exact hj (hz j hn)
  refine ⟨⟨fun h => (h.image m).subset ?_, fun h => (h.preimage hm.injOn).subset ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := hr hj
    exact ⟨i, fun hi => hj ((he i).symm.trans hi), rfl⟩
  · exact fun i hi hb => hi ((he i).trans hb)
  · rw [finsum_congr he, ← finsum_mem_range (f := b) hm, finsum_mem_def,
      Set.indicator_eq_self.mpr hr]

private theorem sum_fibres {I J : Type} (m : I → J) (hm : Injective m)
    (t : Set J) (b : J → ℂ) (v : I → ℂ) (w : J → ℂ)
    (hw : ∀ j, w j = ∑ᶠ i ∈ {i | m i = j}, v i)
    (ht : ∀ i, b (m i) * v i ≠ 0 → m i ∈ t)
    (hf : (support fun j : ↥t => b j * w j).Finite) :
    (support fun i => b (m i) * v i).Finite ∧
    (∑ᶠ j : ↥t, b j * w j) = ∑ᶠ i, b (m i) * v i := by
  let f := t.indicator fun j => b j * w j
  have h₁ := sum_image (Subtype.val : ↥t → J) Subtype.val_injective
    (fun j => b j * w j) f
    (fun j => (Set.indicator_of_mem j.property (fun i => b i * w i)).symm)
    (fun j hj => Set.indicator_of_notMem (s := t) (fun h => hj ⟨⟨j,h⟩, rfl⟩) (fun i => b i * w i))
  have h₂ := sum_image m hm (fun i => b (m i) * v i) f
  have he (i) : b (m i) * v i = f (m i) := by
    unfold f
    by_cases h : m i ∈ t
    · have hs : {x | m x = m i} = {i} := Set.ext fun _ => hm.eq_iff
      rw [Set.indicator_of_mem h, hw, hs, finsum_mem_singleton]
    · rw [Set.indicator_of_notMem h, not_ne_iff.mp (mt (ht i) h)]
  have hz (j) (hj : j ∉ Set.range m) : f j = 0 := by
    have hs : {i | m i = j} = ∅ := Set.eq_empty_of_forall_notMem fun i hi => hj ⟨i,hi⟩
    have hwj : w j = 0 := by rw [hw, hs, finsum_mem_empty]
    by_cases h : j ∈ t
    · simp [f, h, hwj]
    · exact Set.indicator_of_notMem h _
  exact ⟨(h₂ he hz).1.mpr (h₁.1.mp hf), h₁.2.trans (h₂ he hz).2.symm⟩

variable {F : Type} [Field F] [NumberField F]

private theorem level_sum [DecidableEq (Place F)] {A : CoefficientCase.{0,0,0,0} F}
    {V : Finset (Place F)} (Y : A.Enlargement V) (g : A.T.space)
    (h : A.G.toMultipleGroup.IsQuasiSplit) (sM : Y.I.Stable → ℂ)
    (hell : Y.C.EllipticInputs)
    (hsmall : ∀ x ∈ Y.C.ΔEell, Y.D.admissibleΔE x → x ∉ Y.C.Δell → Y.C.bEll h x = 0)
    (hs : Y.StableLarge g sM)
    (hf : (support fun d : ↥Y.D.Δ => Y.C.bEll h d.val * Y.levelStableValue g sM d.val).Finite) :
    (∑ᶠ d, Y.I.leviStableCoefficient Y.C h sM d * A.D.endoscopic d g) =
      ∑ᶠ d : ↥Y.D.Δ, Y.C.bEll h d.val * Y.levelStableValue g sM d.val := by
  have hb : ∀ x, Y.C.bEll h x ≠ 0 → x ∈ Y.C.ΔEell :=
    ((coefficientRecursion Y.C).2.2.2.2.2.2 hell).1
  let k := fun y : A.D.ΔE × Y.I.Stable => Y.I.productE y.1 y.2
  let v := fun y : A.D.ΔE × Y.I.Stable => Y.I.stableClasses.indicator sM y.2 *
    A.D.endoscopic y.1 g
  have ht (y) (hy : Y.C.bEll h (k y) * v y ≠ 0) : k y ∈ Y.D.Δ := by
    obtain ⟨hb', hv⟩ := mul_ne_zero_iff.mp hy
    have hl : y.2 ∈ Y.I.stableClasses := by
      by_contra hl
      exact hv (by simp [v, hl])
    have hm := hb _ hb'
    have ha := hs y.1 y.2 hl hm (by simpa [v, hl] using hv)
    by_contra hn
    exact hb' (hsmall _ hm ha fun hx => hn hx.2)
  obtain ⟨hsupp, he⟩ := sum_fibres k Y.I.productE_injective Y.D.Δ (Y.C.bEll h) v
    (Y.levelStableValue g sM) (fun _ => rfl) ht hf
  rw [he, finsum_curry _ hsupp]
  refine finsum_congr fun d => ?_
  rw [GlobalCentralTorus.UnramifiedProduct.Indexed.leviStableCoefficient,
    finsum_mem_def, finsum_mul]
  refine finsum_congr fun l => ?_
  by_cases hb' : Y.C.bEll h (Y.I.productE d l) = 0
  · by_cases hl : l ∈ Y.I.stableEllipticClasses Y.C <;> simp [k, v, hb', hl]
  have he' : l ∈ Y.I.endoscopicStableClasses Y.C := ⟨d, hb _ hb'⟩
  by_cases hl : l ∈ Y.I.stableClasses
  · rw [Set.indicator_of_mem (show l ∈ Y.I.stableEllipticClasses Y.C from ⟨he', hl⟩)]
    simp only [k, v, Set.indicator_of_mem hl, mul_assoc]
  · rw [Set.indicator_of_notMem (show l ∉ Y.I.stableEllipticClasses Y.C from fun x => hl x.2)]
    simp [v, hl]

private def marked (X : MarkedAction.{0}) : X.Orbit :=
  ⟨X.point, MulAction.mem_orbit_self _⟩

end OrdinaryPairClasses

open OrdinaryPairClasses

theorem ordinaryPairClasses : OrdinaryPairClassesStatement := by
  intro F _ _
  refine ⟨?_, ?_, ?_⟩
  · intro A L X h f j hs hr
    constructor
    · intro δ hd
      rcases hd with hd | ⟨i, ν, hν, hn⟩
      · exact hd.2
      exact ((hr i).2.2 δ ν hn).mpr hν.2
    unfold LeviRows.evaluate
    let z : (X.rows f j).Datum := .inr ⟨X.quasiSplit h j⟩
    rw [finsum_eq_single _ z]
    · change (1 : ℂ) * _ = _
      rw [one_mul]
      rfl
    · rintro (e|q) hn
      · apply mul_eq_zero_of_right
        apply finsum_eq_zero_of_forall_eq_zero
        intro i
        change _ * X.S j (.inl e) i f = 0
        rw [hs.2 j e.val i, LinearMap.zero_apply, mul_zero]
      · exact (hn (congrArg Sum.inr (Subsingleton.elim q _))).elim
  · intro _ A L V X t q sM H j hf
    exact level_sum (X.sub j) (t j) (q j) (sM j) (H.elliptic j)
      (H.smaller j (q j)) (H.large j) hf
  intro E D ι O S T hs ht N ms mt R hc H k b c hb hd hcoeff hf
  have hag := (coefficientTransport S T hs ht N ms mt R hc b c hb hd).1
  have compare (x : D.Left) (y : D.Right) (he : O.left x = O.right y) :
      (support fun i => D.coeff y.1 y.2.1 i * D.value y.1 y.2.1 y.2.2 i).Finite ∧
      (∑ᶠ d, H.term k b x d) = D.auxiliary y := by
    obtain ⟨X, hX, m, hmatch, hz⟩ := H.matchRow x y he
    have hval (d) : H.term k b x d =
        D.coeff y.1 y.2.1 (m d) * D.value y.1 y.2.1 y.2.2 (m d) := by
      have ha := (hag _ _ X hX k d.val.1).2.1 d.val.2
      rw [LeviExtensionSum.OrdinaryOrbits.Rows.term, ha, hcoeff y (m d),
        (hmatch d).1, (hmatch d).2]
      rw [mul_comm (X.scale d.val : ℂ), mul_assoc]
      rfl
    have hv (i) (hi : i ∉ Set.range m) :
        D.coeff y.1 y.2.1 i * D.value y.1 y.2.1 y.2.2 i = 0 := mul_eq_zero.mpr (hz i hi)
    have hh := sum_image m m.injective (H.term k b x)
      (fun i => D.coeff y.1 y.2.1 i * D.value y.1 y.2.1 y.2.2 i) hval hv
    exact ⟨hh.1.mp (hf x), hh.2⟩
  let x (p : O.P) : {i | O.left i = p} := (O.leftLabels p).some.symm
    (marked (O.X p).outer, marked (O.X p).prime.levis)
  let y (p : O.P) : {i | O.right i = p} := (O.rightLabels p).some.symm
    (marked (O.X p).ambient.levis, marked (O.X p).ambient.relative, marked (O.X p).extensions)
  have hw (p) := (ordinaryLeviWeights.{0,0,0,0,0} (F := F)).1 (O.X p) (O.globalData p)
  refine ⟨?_, ⟨O.P, O.X, O.left, O.right, O.leftLabels, O.rightLabels,
    fun i => (O.group i).trans (hw _).1, O.primeWeyl, O.starWeyl,
    fun j => (O.levi j).trans (hw _).2.1, fun j => (O.extension j).trans (hw _).2.2,
    fun p => D.auxiliary (y p).val, ?_, ?_⟩⟩
  · intro r d t
    let j : D.Right := ⟨r,d,t⟩
    exact (compare (x (O.right j)).val j (x (O.right j)).property).1
  · intro i
    exact (compare i (y (O.left i)).val (y (O.left i)).property.symm).2
  · intro j
    let i := x (O.right j)
    exact (compare i.val j i.property).2.symm.trans
      (compare i.val (y (O.right j)).val (i.property.trans (y (O.right j)).property.symm)).2

end Langlands.Stabilization.Geometric
