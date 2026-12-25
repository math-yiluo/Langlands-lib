import Langlands.Stabilization.Global.HeckeFamilyProduct

/-! # Proof of products of local compatible families

The symmetric representative of a product of local tests with the outside
unit is built by replacing one coordinate at a time, and the representatives
of the source and target products assemble into a compatible family. See
`HeckeFamilyProductProof.md`. -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

namespace HeckeData

/-- Removing the component at `v` leaves the identity at `v`. -/
theorem atPlace_awayPart_self (v : Place F) (x : AdelicGroupPoints F G) :
    atPlace F G v (awayPart v x).val = 1 := by
  show atPlace F G v ((ofPlace F G v (atPlace F G v x))⁻¹ * x) = 1
  rw [map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel]

/-- Removing the component at `v` keeps every other component. -/
theorem atPlace_awayPart_of_ne {v w : Place F} (h : w ≠ v) (x : AdelicGroupPoints F G) :
    atPlace F G w (awayPart v x).val = atPlace F G w x := by
  show atPlace F G w ((ofPlace F G v (atPlace F G v x))⁻¹ * x) = atPlace F G w x
  rw [map_mul, map_inv, atPlace_ofPlace_of_ne F G v w h, inv_one, one_mul]

/-- The outside value depends only on the components at the finite places
outside the given set. -/
theorem outsideValue_congr (D : HeckeData F G)
    (K : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (T : Finset (FinitePlace F)) {x y : AdelicGroupPoints F G}
    (h : ∀ p ∉ T, atPlace F G (.inr p) x = atPlace F G (.inr p) y) :
    D.outsideValue K T x = D.outsideValue K T y := by
  have e : D.OutsideShift K T x = D.OutsideShift K T y := by
    funext z
    apply propext
    unfold OutsideShift
    refine and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun p => imp_congr_right fun hp => ?_))
    rw [map_mul, map_mul, h p hp]
  unfold outsideValue
  rw [e]

namespace ProductAt

variable {D : HeckeData F G} {τ : Symmetries F G} {S : Finset (Place F)}

/-- After replacing the coordinates in `T` one at a time, the test is the
partial product times the initial test evaluated after clearing `T`. -/
theorem exists_partial (M : D.ProductAt τ S) (f : ∀ v : S, D.localTests τ v.val)
    (h₀ : D.symmetric τ) (T : Finset S) :
    ∃ g : D.symmetric τ, ∀ x y : AdelicGroupPoints F G,
      (∀ w : Place F, (∀ v ∈ T, v.val ≠ w) → atPlace F G w y = atPlace F G w x) →
      (∀ v ∈ T, atPlace F G v.val y = 1) →
      g.val x = (∏ v ∈ T, (f v).val (atPlace F G v.val x)) * h₀.val y := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨h₀, fun x y hy _ => ?_⟩
    have : y = x := ext_atPlace F G fun w => hy w (by simp)
    simp [this]
  | insert v T hv ih =>
    obtain ⟨g, hg⟩ := ih
    let k : D.awayTests τ v.val := ⟨fun y => g.val (ofPlace F G v.val 1 * y.val),
      Submodule.subset_span ⟨g, 1, rfl⟩⟩
    refine ⟨D.prodAt τ v.val (M.split v) (f v) k, fun x y hy h1 => ?_⟩
    have e := hg (awayPart v.val x).val y ?_ ?_
    · show (f v).val (atPlace F G v.val x) *
          g.val (ofPlace F G v.val 1 * (awayPart v.val x).val) = _
      rw [map_one, one_mul, e, Finset.prod_insert hv, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [atPlace_awayPart_of_ne]
      intro huv
      exact hv (Subtype.ext huv ▸ hu)
    · intro w hw
      by_cases hwv : w = v.val
      · subst hwv
        rw [h1 v (Finset.mem_insert_self _ _), atPlace_awayPart_self]
      · rw [atPlace_awayPart_of_ne hwv]
        apply hy w
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Ne.symm hwv
        · exact hw u hu
    · intro u hu
      exact h1 u (Finset.mem_insert_of_mem hu)

/-- The product of local tests with the outside unit has a unique symmetric
representative, with the given local factor at every place of `S`. -/
theorem existsUnique_represents (hP : PlaceTestsStatement) (M : D.ProductAt τ S)
    (f : ∀ v : S, D.localTests τ v.val) : ∃! g, M.Represents f g := by
  obtain ⟨h₀, hh₀⟩ := M.unit
  obtain ⟨g, hg⟩ := exists_partial M f h₀ Finset.univ
  have hval : g.val = M.tensor f := by
    funext x
    have hy : (((finiteSetDecomposition F G S).symm x).2 : AdelicGroupPoints F G) ∈
        awayKernel F G S := ((finiteSetDecomposition F G S).symm x).2.property
    rw [hg x (((finiteSetDecomposition F G S).symm x).2 : AdelicGroupPoints F G) ?_ ?_,
      hh₀ _ hy, tensor]
    · congr 1
      apply outsideValue_congr
      intro p hp
      apply atPlace_finiteSetDecomposition_symm_snd_of_not_mem
      exact fun h => hp (Finset.mem_preimage.mpr h)
    · intro w hw
      apply atPlace_finiteSetDecomposition_symm_snd_of_not_mem
      intro hwS
      exact hw ⟨w, hwS⟩ (Finset.mem_univ _) rfl
    · intro v _
      exact hy v.val v.property
  refine ⟨g, ⟨hval, fun v => ?_⟩, fun g' hg' => Subtype.ext (hg'.value.trans hval.symm)⟩
  let k : awayKernel F G {v.val} → ℂ := fun y =>
    (∏ u ∈ Finset.univ.erase v, (f u).val (atPlace F G u.val y.val)) *
      D.outsideValue M.K (finitePlacesIn S) y.val
  have hk : multiplyAt v.val (f v).val k = M.tensor f := by
    funext x
    show (f v).val (atPlace F G v.val x) *
        ((∏ u ∈ Finset.univ.erase v, (f u).val (atPlace F G u.val (awayPart v.val x).val)) *
          D.outsideValue M.K (finitePlacesIn S) (awayPart v.val x).val) =
      (∏ u : S, (f u).val (atPlace F G u.val x)) * D.outsideValue M.K (finitePlacesIn S) x
    have hprod : (∏ u ∈ Finset.univ.erase v,
        (f u).val (atPlace F G u.val (awayPart v.val x).val)) =
        ∏ u ∈ Finset.univ.erase v, (f u).val (atPlace F G u.val x) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [atPlace_awayPart_of_ne]
      intro huv
      exact (Finset.mem_erase.mp hu).1 (Subtype.ext huv)
    have hout : D.outsideValue M.K (finitePlacesIn S) (awayPart v.val x).val =
        D.outsideValue M.K (finitePlacesIn S) x := by
      apply outsideValue_congr
      intro p hp
      apply atPlace_awayPart_of_ne
      intro hpv
      exact hp (Finset.mem_preimage.mpr (hpv ▸ v.property))
    rw [hprod, hout, ← mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun u => (f u).val (atPlace F G u.val x))
        (Finset.mem_univ v)]
  by_cases hf : (f v).val = 0
  · refine ⟨0, Subtype.ext ?_⟩
    funext x
    show g.val x = (f v).val (atPlace F G v.val x) * 0
    rw [mul_zero, hval, tensor, Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hf]; rfl),
      zero_mul]
  · have hmem : multiplyAt v.val (f v).val k ∈ D.symmetric τ := by
      rw [hk, ← hval]
      exact g.property
    have hk' := ((hP D τ v.val).2.1 (f v).val k hmem).2 hf
    exact ⟨⟨k, hk'⟩, Subtype.ext (hval.trans hk.symm)⟩

end ProductAt
end HeckeData

/-- Products of local compatible families: unique symmetric representatives
of products with the outside unit, and their assembly into a compatible
family. -/
theorem heckeFamilyProduct : HeckeFamilyProductStatement.{u, i, r} := by
  intro hP F _ _ G _ D τ S
  refine ⟨fun M f => HeckeData.ProductAt.existsUnique_represents hP M f, ?_⟩
  intro W _ _ L a A U B hB g hg
  choose f hf using hg
  obtain ⟨s, hs, -⟩ := HeckeData.ProductAt.existsUnique_represents hP B.source f
  choose t ht using fun e : U =>
    HeckeData.ProductAt.existsUnique_represents hP (B.target e) (fun v => g v e)
  let Yf : ∀ e, A.Test e := fun e => if h : e ∈ U then t ⟨e, h⟩ else 0
  have hfin : Set.Finite {e | Yf e ≠ 0} := by
    refine U.finite_toSet.subset fun e he => ?_
    by_contra h
    exact he (dite_eq_right h)
  let src : D.space := ⟨s.val, s.property.1⟩
  have hsrc : src.val = B.source.tensor f := hs.value
  have hmatch : A.Matches src Yf := by
    intro e
    by_cases he : e ∈ U
    · funext j
      obtain ⟨b, hb, eb⟩ := hB.source src f hsrc ⟨e, he⟩ j
      obtain ⟨c, hc, ec⟩ := hB.target ⟨e, he⟩ (t ⟨e, he⟩) (fun v => g v ⟨e, he⟩)
        (ht ⟨e, he⟩).1.value j
      have hu : (fun p : {p // p ∉ finitePlacesIn S} => B.targetUnit ⟨e, he⟩ p.val j) =
          fun p => B.sourceUnit ⟨e, he⟩ p.val j :=
        funext fun p => by rw [hB.units ⟨e, he⟩ p.val p.property]
      rw [hu] at hc
      have hbc : b = c := hb.unique hc
      have hY : Yf e = t ⟨e, he⟩ := dite_eq_left he
      rw [hY, eb, ec, hbc]
      congr 2
      exact Finset.prod_congr rfl fun v _ => congrFun (hf v ⟨e, he⟩) j
    · rw [hB.inactive src f hsrc e he]
      have hY : Yf e = 0 := dite_eq_right he
      rw [hY, map_zero]
  refine ⟨⟨Yf, hfin, src, hmatch⟩, ⟨fun e he => dite_eq_right he, fun e => ?_⟩, ?_⟩
  · show (B.target e).Represents (fun v => g v e) (Yf e.val)
    have hY : Yf e.val = t e := dite_eq_left e.property
    rw [hY]
    exact (ht e).1
  · intro Y hY
    apply Subtype.ext
    funext e
    show A.member e Y = Yf e
    by_cases he : e ∈ U
    · have h' : Yf e = t ⟨e, he⟩ := dite_eq_left he
      rw [h']
      exact (ht ⟨e, he⟩).2 _ (hY.active ⟨e, he⟩)
    · have h' : Yf e = 0 := dite_eq_right he
      rw [h']
      exact hY.inactive e he

end Langlands.Stabilization.Global
