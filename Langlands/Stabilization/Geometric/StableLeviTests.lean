import Langlands.Stabilization.Geometric.UnipotentSystemSources

/-! # Changes of stable Levi labels by evaluation on paired tests -/

noncomputable section

open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.StableLeviLabel

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}
    (D E : StableLeviLabel.{u,v,w,r} F S)

abbrev Extended := D.B.D.delta D.δ.val.1
abbrev Space := D.B.D.U D.δ.val.1

/-- A pair of tests carries a common normalization factor for the distributions
in a part. It suffices to have partners for all tests on the right. -/
structure TestChange where
  matchTest : D.B.T.space → E.B.T.space → ℂ → Prop
  total : ∀ g, ∃ f k, matchTest f g k
  ordinary : D.Ordinary ≃ E.Ordinary
  extended : D.Extended ≃ E.Extended
  selected : extended D.δ.val.2 = E.δ.val.2
  orbital : ∀ f g k, matchTest f g k → ∀ i,
    k * (D.B.D.A D.δ.val.1 i).val f = (E.B.D.A E.δ.val.1 (ordinary i)).val g
  endoscopic : ∀ f g k, matchTest f g k → ∀ i,
    k * (D.B.D.B D.δ.val.1 i).val f = (E.B.D.B E.δ.val.1 (extended i)).val g
  elliptic : ∀ f g k, matchTest f g k →
    k * (D.B.C.ellipticVector D.δ.val.1).val f = (E.B.C.ellipticVector E.δ.val.1).val g

namespace TestChange

variable {D E} (T : D.TestChange E)

/-- If the basis vectors and one distribution have the same comparison law,
then the coordinates of that distribution agree. -/
theorem repr_eq {ι κ : Type*} (a : Module.Basis ι ℂ D.Space) (b : Module.Basis κ ℂ E.Space)
    (e : ι ≃ κ) (x : D.Space) (y : E.Space)
    (hab : ∀ f g k, T.matchTest f g k → ∀ i, k * (a i).val f = (b (e i)).val g)
    (hxy : ∀ f g k, T.matchTest f g k → k * x.val f = y.val g) (i : ι) :
    a.repr x i = b.repr y (e i) := by
  have he : a.equiv b e x = y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro g
    obtain ⟨f, k, h⟩ := T.total g
    let l : D.Space →ₗ[ℂ] ℂ := (LinearMap.applyₗ f).comp D.Space.subtype
    let m : E.Space →ₗ[ℂ] ℂ := (LinearMap.applyₗ g).comp E.Space.subtype
    have hm : m.comp (a.equiv b e).toLinearMap = k • l := by
      apply a.ext
      intro j
      change m (a.equiv b e (a j)) = k * (a j).val f
      rw [Module.Basis.equiv_apply]
      exact (hab f g k h j).symm
    exact (LinearMap.congr_fun hm x).trans (hxy f g k h)
  have hr : (b.reindex e.symm).repr y = a.repr x := by
    rw [← he]
    exact LinearEquiv.apply_symm_apply _ _
  rw [← hr, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm]

theorem invariant (i : D.Ordinary) : D.B.C.invariant .elliptic D.δ.val.1 i =
    E.B.C.invariant .elliptic E.δ.val.1 (T.ordinary i) := by
  have h := T.repr_eq (D.B.D.A _) (E.B.D.A _) T.ordinary _ _ T.orbital T.elliptic i
  simpa only [CoefficientFamilies.ellipticVector, LinearEquiv.apply_symm_apply] using h

theorem inverse (i : D.Ordinary) : D.B.D.inverse ⟨D.δ.val.1,i⟩ D.δ.val =
    E.B.D.inverse ⟨E.δ.val.1,T.ordinary i⟩ E.δ.val := by
  have h := T.repr_eq (D.B.D.B _) (E.B.D.B _) T.extended (D.B.D.A _ i)
    (E.B.D.A _ (T.ordinary i)) T.endoscopic (fun f g k hf => T.orbital f g k hf i) D.δ.val.2
  rw [T.selected] at h
  exact (Finsupp.embDomain_apply_self _ _ _).trans (h.trans (Finsupp.embDomain_apply_self _ _ _).symm)

/-- Compare the actual proper auxiliary indices before selecting a fibre.
Only images in the two parts under consideration have to correspond. -/
structure Auxiliaries (T : D.TestChange E) where
  index : D.B.C.proper.Pair ≃ E.B.C.proper.Pair
  image : ∀ a j, (D.B.C.proper.aux a.1).image a.2 = some ⟨D.δ.val.1, j⟩ ↔
    (E.B.C.proper.aux (index a).1).image (index a).2 = some ⟨E.δ.val.1, T.extended j⟩
  elliptic : ∀ a, a ∈ D.B.C.lowerEll ↔ index a ∈ E.B.C.lowerEll
  admissible : ∀ a, (D.B.C.proper.aux a.1).basis.admissibleΔE a.2.val ↔
    (E.B.C.proper.aux (index a).1).basis.admissibleΔE (index a).2.val
  weight : ∀ a, (D.B.C.proper.aux a.1).weight = (E.B.C.proper.aux (index a).1).weight

namespace Auxiliaries

variable {T} (P : T.Auxiliaries)

def fibre : D.Pair ≃ E.Pair :=
  (P.index.prodCongr T.extended).subtypeEquiv fun x => P.image x.1 x.2

theorem relevant (x : D.Pair) : D.Relevant x ↔ E.Relevant (P.fibre x) := by
  have hi : x.val.2 = D.δ.val.2 ↔ T.extended x.val.2 = E.δ.val.2 := by
    rw [← T.selected, EmbeddingLike.apply_eq_iff_eq]
  exact and_congr hi (and_congr (P.elliptic x.val.1) (P.admissible x.val.1))

theorem weight_eq (x : D.Pair) : D.B.C.weight x = E.B.C.weight (P.fibre x) :=
  congrArg (fun q : ℚ => (q : ℂ)) (P.weight x.val.1)

end Auxiliaries
end TestChange

variable {D E} {C : CoefficientSystem.{u,v,w,r} F} (X : C.Resolved)

/-- Changes inside one simultaneous system. The comparison stops as soon
as the two occurrences have the very same label. -/
inductive Related : StableLeviLabel.{u,v,w,r} F S → StableLeviLabel.{u,v,w,r} F S → Prop
  | same {D : StableLeviLabel.{u,v,w,r} F S} (h : D.B ∈ X.cases) : Related D D
  | paired {D E : StableLeviLabel.{u,v,w,r} F S}
      (h : D.B ∈ X.cases) (k : E.B ∈ X.cases) (T : D.TestChange E)
      (P : T.Auxiliaries)
      (children : ∀ x (hx : D.Relevant x),
        Related (D.child (X.lowerFamilies h) x hx)
          (E.child (X.lowerFamilies k) (P.fibre x) ((P.relevant x).mp hx))) :
      Related D E

theorem related_of_setting (h : D.B ∈ X.cases) (k : E.B ∈ X.cases)
    (hs : D.B.setting = E.B.setting) (hd : HEq D.δ.val E.δ.val) : Related X D E := by
  have he := X.eq_of_setting h k hs
  obtain ⟨A, _, _, δ, _, _⟩ := D
  obtain ⟨B, _, _, ε, _, _⟩ := E
  change A = B at he
  subst B
  have hd' : δ = ε := Subtype.ext (eq_of_heq hd)
  cases hd'
  exact .same h

/-- A change on tests gives the two coordinate identifications at each
node and the image comparison gives the reindexing of the proper sum. -/
def changes : Changes.{u,v,w,r} F S where
  rel := Related X
  align := by
    intro D E h
    cases h with
    | same h =>
      exact ⟨⟨X.lowerFamilies h, X.lowerFamilies h, Equiv.refl _, fun _ => rfl, fun _ => rfl,
        Equiv.refl _, fun _ => Iff.rfl, fun _ _ => rfl,
        fun x _ => .same (X.auxiliary_mem h x.val.1.1)⟩⟩
    | paired h k T P children =>
      exact ⟨⟨X.lowerFamilies h, X.lowerFamilies k, T.ordinary, T.invariant, T.inverse,
        P.fibre, P.relevant, fun x _ => P.weight_eq x, children⟩⟩

theorem Related.coeff_eq (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (h : Related X D E) : D.coeff = E.coeff :=
  (changes X).coeff_eq hrec h

end Langlands.Stabilization.Geometric.StableLeviLabel
