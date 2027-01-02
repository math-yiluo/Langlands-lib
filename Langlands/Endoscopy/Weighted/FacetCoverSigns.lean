import Langlands.Endoscopy.Weighted.FacetRechartWords

/-! # Integral signs for normalized reflection representatives in two charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Rechart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] Facet.affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "BC'" => GroupScheme.baseChange (algebraBaseMap L K')

variable {C : Chart R P} {E : Chart R Q} {W : Words R}

namespace Presentation

variable (f : Presentation C W) (g : Presentation E W)

open private line from Langlands.Endoscopy.Weighted.FacetRechartWords

private theorem wordSign (l : List W.base) (a b : R)
    (eb : wordAction C (l.map f.b) (D.datum.root a) = D.datum.root b) :
    ∃ ε : ℤˣ,
      adjoint C.G K (embed C ((l.map f.b).map f.m.simpleLift).prod) (C.root a) =
        ((ε : ℤ) : K) • C.root b ∧
      adjoint E.G K' (embed E ((l.map g.b).map g.m.simpleLift).prod) (E.root a) =
        ((ε : ℤ) : K') • E.root b := by
  have e : simpleWord C.p.toSplitPinning (l.map f.b ++ (W.word a).map f.b) •
      C.p.toSplitPinning.rootDatum.root (f.b (W.start a)).val =
      simpleWord C.p.toSplitPinning ((W.word b).map f.b) •
        C.p.toSplitPinning.rootDatum.root (f.b (W.start b)).val := by
    have happ (u v : List C.p.base.support) : simpleWord C.p.toSplitPinning (u ++ v) =
        simpleWord C.p.toSplitPinning u * simpleWord C.p.toSplitPinning v := by
      simp [simpleWord, List.prod_append]
    rw [happ, mul_smul, f.weight, f.weight, ← wordAction_apply, eb]
  let : Infinite K := infinite_of_isSepClosed K
  let : Infinite K' := infinite_of_isSepClosed K'
  obtain ⟨ε, h₁, h₂⟩ := PinnedWordSign.pinnedWordSign f.m g.m (f.b.symm.trans g.b)
    (exists_ne_zero_one_add_ne_zero K) (exists_ne_zero_one_add_ne_zero K')
    (words_pairing C.L E.L f.b g.b f.index g.index) _ _ _ _ e
  refine ⟨ε, line f h₁, line g ?_⟩
  simpa only [List.map_append, List.map_map, Function.comp_def, Equiv.trans_apply,
    Equiv.symm_apply_apply] using h₂

private theorem liftSignSide {S : Set D.I} {M : Chart S P} {h : S ⊆ R} {i : M.G ⟶ C.G}
    (hi : C.Restricts M h i) (a b c : S) {n : Points K M.G} (hn : M.IsRootLift a 1 n)
    (r : R) (δ ε : ℤˣ)
    (l : List W.base) (hl : l = W.word (Set.inclusion h a))
    (j : W.base) (hj : j = W.start (Set.inclusion h a))
    (hb : adjoint C.G K (embed C ((l.map f.b).map f.m.simpleLift).prod) (C.root r) =
        ((δ : ℤ) : K) • C.root (Set.inclusion h b))
    (hc : adjoint C.G K (embed C (((l ++ [j]).map f.b).map f.m.simpleLift).prod) (C.root r) =
        ((ε : ℤ) : K) • C.root (Set.inclusion h c)) :
    adjoint M.G K n (M.root b) = (((δ * ε : ℤˣ) : ℤ) : K) • M.root c := by
  have he := lift_eq f.m (l.map f.b) (f.b j) hi a f.unit
    (by rw [hl, hj]; exact f.raw _) hn
  have ht : C.point (cartanCoroot C.p.toSplitPinning (f.b j).val (1 : Kˣ)⁻¹) = 1 := by
    simp only [inv_one, cartanCoroot, Chart.point, map_one, MonObj.one_comp, mul_one, mul_inv_cancel]
  rw [ht, one_mul] at he
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, map_mul] at hc
  apply hi.subsystem.injective
  rw [SplitExistence.targetMapLinear_adjoint, hi.map_root, map_smul, hi.map_root]
  have hδ : ((δ : ℤ) : K) • ((δ : ℤ) : K) • C.root (Set.inclusion h b) = C.root (Set.inclusion h b) := by
    rcases Int.units_eq_one_or δ with rfl | rfl <;> simp
  rw [← hδ, ← hb, map_smul, ← Module.End.mul_apply, ← map_mul, he, inv_mul_cancel_right,
    map_mul, hc, smul_smul, Units.val_mul, Int.cast_mul]

include f g in
private theorem liftSign {S : Set D.I} {M : Chart S P} {M' : Chart S Q}
    {h : S ⊆ R} {i : M.G ⟶ C.G} {i' : M'.G ⟶ E.G}
    (hi : C.Restricts M h i) (hi' : E.Restricts M' h i') (a b c : S)
    (e : D.datum.reflection a (D.datum.root b) = D.datum.root c)
    {n : Points K M.G} {n' : Points K' M'.G} (hn : M.IsRootLift a 1 n) (hn' : M'.IsRootLift a 1 n') :
    ∃ ε : ℤˣ, adjoint M.G K n (M.root b) = ((ε : ℤ) : K) • M.root c ∧
      adjoint M'.G K' n' (M'.root b) = ((ε : ℤ) : K') • M'.root c := by
  let l := W.word (Set.inclusion h a)
  let j := W.start (Set.inclusion h a)
  obtain ⟨π, hπ⟩ := (f.paired g l).index
  obtain ⟨r, hr⟩ := π.surjective (Set.inclusion h b)
  have hb := hπ r
  rw [hr] at hb
  have hc : wordAction C ((l ++ [j]).map f.b) (D.datum.root r) = D.datum.root (Set.inclusion h c) := by
    have hs : wordAction C ((l ++ [j]).map f.b) =
        wordAction C (l.map f.b) * D.datum.reflection j.val := by
      ext χ
      apply C.L.weight.injective
      rw [LinearEquiv.mul_apply, wordAction_apply, wordAction_apply, ← f.index j,
        ← C.L.conjugate_apply, C.L.reflection]
      simp only [simpleWord, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one, mul_smul]
      rfl
    have hf := word_reflection (l.map f.b) (f.b j) (Set.inclusion h a) (f.weight _)
    rw [f.index] at hf
    rw [hs, hf, LinearEquiv.mul_apply, hb]
    exact e
  obtain ⟨δ, h₁, h₂⟩ := f.wordSign g l r _ hb
  obtain ⟨ε, h₃, h₄⟩ := f.wordSign g _ r _ hc
  exact ⟨δ * ε, f.liftSignSide hi a b c hn r δ ε l rfl j rfl h₁ h₃,
    g.liftSignSide hi' a b c hn' r δ ε l rfl j rfl h₂ h₄⟩

end Presentation

/-- Matching normalized lifts act by exactly the same integral sign, including
when the charts have inherited their vectors from larger root systems. -/
theorem normalizedLiftSign {U : Set D.I} {V : Words U} {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy V) (hE : E.NormalizedBy V) (a b c : R)
    (e : D.datum.reflection a (D.datum.root b) = D.datum.root c)
    {n : Points K C.G} {n' : Points K' E.G} (hn : C.IsRootLift a 1 n) (hn' : E.IsRootLift a 1 n') :
    ∃ ε : ℤˣ, adjoint C.G K n (C.root b) = ((ε : ℤ) : K) • C.root c ∧
      adjoint E.G K' n' (E.root b) = ((ε : ℤ) : K') • E.root c := by
  obtain ⟨T, h, i, ht, hi⟩ := hC
  obtain ⟨T', h', i', ht', hi'⟩ := hE
  obtain ⟨f⟩ := Presentation.exists_of_good hp hr ht
  obtain ⟨g⟩ := Presentation.exists_of_good hp hr ht'
  exact f.liftSign g hi hi' a b c e hn hn'

end Langlands.Endoscopy.Weighted.Facet.Rechart
