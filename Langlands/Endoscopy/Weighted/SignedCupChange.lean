import Langlands.Endoscopy.Weighted.SignedPeriodPairing

/-! # Transport of the signed logarithmic cup between chambers -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.RootSigns.Exponential.Duality
open Principal TorusLogarithm WeylCup

variable {G I A B F U V K T W H M : Type*} [Group G] [CommGroup A] [CommGroup B]
  [CommGroup F] [CommGroup U] [CommGroup V] [CommGroup K] [CommGroup T] [CommGroup W]
  [CommGroup H] [CommGroup M] [Fintype I] [MulDistribMulAction G M]
  {w : F →* K} {L : TorusComplex G A B} {Y : TorusComplex G U V} {s : RootSigns G I}
  {b : G →* MulAut F} {a : G →* MulAut K} {t : s.Coordinates b L} {r : s.Coordinates a Y}
  {p : L.Map Y} {e : Exponential t r p w} {X : TorusComplex G T W} {c : G →* MulAut H}
  {m : s.Coordinates c X} {E : TorusLogCup X p M} {χ : w.ker →* H →* M}
  (D : e.Duality m E χ) (l : I → Bool)

/-- The correction factors for a change of chamber enter the base and
auxiliary evaluations with opposite signs. -/
theorem change : CupChange D.cup (D.reorient l).cup
    (m.changeCoords l) (r.changeCoords l) (t.changeCoords l) where
  exp₀ := e.change₀ l
  exp₁ := e.change₁ l
  left x x' hx y := by
    have hb : base x' = base x := by
      have h := congrArg Prod.fst hx.symm
      exact Subtype.ext h
    have he (i : I) : extra x' i = extra x i * (if l i then e.rootPeriod i (base x) else 1) := by
      apply Subtype.ext
      change x'.val.2 i = _
      rw [← hx]
      change x.val.2 i * (if l i then t.root i x.val.1 else 1) = _
      split <;> rfl
    change pair E.left χ x y = pair E.left χ x' (y.1 * m.changeProduct l y.2,y.2)
    erw [pair_apply,pair_apply,hb]
    simp only [he,map_mul,MonoidHom.mul_apply,Finset.prod_mul_distrib]
    rw [D.left_product,mul_div_mul_comm,div_self',mul_one]
  right x x' hx y := by
    have he (i : I) : extra x' i = extra x i := by
      have h := congrArg Prod.snd hx.symm
      exact Subtype.ext (congrFun h i)
    have hb : base x' = base x * ∏ i, if l i then e.corootPeriod i (extra x i) else 1 := by
      apply Subtype.ext
      change x'.val.1 = _
      rw [← hx,Subgroup.coe_mul]
      apply congrArg (x.val.1 * ·)
      change t.changeProduct l x.val.2 = p.f₀.ker.subtype (∏ i,
        if l i then e.corootPeriod i (extra x i) else 1)
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      split <;> rfl
    change pair E.right χ x y = pair E.right χ x' (y.1,y.2 * m.changeValues l y.1)
    erw [pair_apply,pair_apply,hb]
    simp only [he,map_mul,MonoidHom.mul_apply,Pi.mul_apply,Finset.prod_mul_distrib]
    rw [D.right_product,mul_div_mul_comm,div_self',mul_one]

end Langlands.Endoscopy.Weighted.RootSigns.Exponential.Duality

namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal RootSigns
variable {G I U V K : Type*} [Group G] [CommGroup U] [CommGroup V] [CommGroup K]
  [Fintype I] {Y : TorusComplex G U V} {s : RootSigns G I} {a : G →* MulAut K}
  {r : s.Coordinates a Y} {l : I → Bool} {x x' : (G → U × (I → K)) × (V × (I → K))}

/-- A representative in the new chamber, using any one boundary shift. -/
def InChamber (r : s.Coordinates a Y) (l : I → Bool)
    (x x' : (G → U × (I → K)) × (V × (I → K))) : Prop :=
  ∃ u, (r.change l).push x * (r.reorient l).common.full.boundary u = x'

theorem InChamber.cycle (H : InChamber r l x x') (hx : r.common.full.IsCycle x)
    (hr : (r.reorient l).common.full.regular x'.1) : (r.reorient l).common.full.IsCycle x' := by
  obtain ⟨u,rfl⟩ := H
  have hy := (r.change l).cycle (WeylCup.cycle (MonoidHom.id G) hx)
  have hz := shiftedCycle hy u trivial
  exact ⟨hr,hz.2⟩

variable {A B F T W H M : Type*} [CommGroup A] [CommGroup B] [CommGroup F] [CommGroup T]
  [CommGroup W] [CommGroup H] [CommGroup M] [MulDistribMulAction G M]
  {w : F →* K} {L : TorusComplex G A B} {b : G →* MulAut F} {t : s.Coordinates b L}
  {p : L.Map Y} {e : Exponential t r p w} {X : TorusComplex G T W} {c : G →* MulAut H}
  {m : s.Coordinates c X} {E : TorusLogCup X p M} {χ : w.ker →* H →* M}
  {z z' : (G → T × (I → H)) × (W × (I → H))}

theorem InChamber.reflection (hz : InChamber m l z z') (hx : InChamber r l x x')
    (D : e.Duality m E χ) (g : G)
    (h₀ : ∀ u, m.common.full.regular (z * m.common.full.boundary u).1)
    (h₁ : ∀ u, r.common.full.regular (x * r.common.full.boundary u).1)
    (hc : ∀ u, r.common.full.regular ((x * r.common.full.boundary u) ^ 3).1)
    (P : ReflectionTest (D.reorient l).cup g z' x') : ReflectionTest D.cup g z x := by
  obtain ⟨u,rfl⟩ := hz
  obtain ⟨v,rfl⟩ := hx
  exact (D.change l).reflection u v h₀ h₁ hc P

end Langlands.Endoscopy.Weighted.WeylCup

namespace Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words
open Principal
variable {G Γ : Type} {I K U V J : Type*} [Group G] [CommGroup K] [CommGroup U] [CommGroup V]
  [Group Γ] [Fintype I] [Group J] [MulDistribMulAction G J]
  {C : TorusComplex G U V} {a : G →* MulAut K} {s : RootSigns G I}
  {L : SignedAction Γ s} {r : s.Coordinates a C} {j : U →* J} {n m : G → J}
  {g : J} {v : V} {A B : I → K} (w : L.Words r j n m g v A B)

theorem chamber (l : I → Bool) (f : I → K → K)
    (he : ∀ g i z, a g (f (s.back g i) z) = f i (a g z))
    (hf : ∀ i, f i (r.root i v) / f i (r.root i v)⁻¹ * (A i / B i) = r.root i v)
    (hr : C.regular (w.corrected f)) :
    InChamber r l (w.input f he hf hr).fill
      ((r.reorient l).correctedFill v f (fun h => r.wordChange l (A / B) h * w.y h)) :=
  ⟨_,w.change_fill l f he hf hr⟩

end Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words
