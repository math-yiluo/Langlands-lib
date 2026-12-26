import Langlands.Stabilization.Global.HeckeAssembly
import Langlands.Global.AdelicL2CommonLevel
import Langlands.Stabilization.Global.HeckeFamilyProductProof

/-! # Closure under restricted products with a joint infinite factor -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Stabilization.Global
namespace HeckeData

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {D : HeckeData F G} {σ : Symmetries F G}

local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "H" => (D.symmetric σ)
local notation "P" => FinitePlace F
local notation:max "evalAt" p:max => atPlace F G (Sum.inr p)

private theorem mixMul (x y u v : A) : mix (x * u) (y * v) = mix x y * mix u v := by
  simp only [mix, map_mul, pair_mul]

private theorem mixRight (x y z : A) : mix (x * z) y = mix x y * mix z 1 ∧
    mix 1 (x * z) = mix 1 x * mix 1 z := by
  simp only [mix, map_mul, pair_mul, map_one, mul_one, and_self]

private theorem mixLeft (x y z : A) : mix (z * x) y = mix z 1 * mix x y ∧
    mix 1 (z * x) = mix 1 z * mix 1 x := by
  simp only [mix, map_mul, pair_mul, map_one, one_mul, and_self]

private theorem mixInf (a : Ai) : mix (ofInfinite F G a) 1 = ofInfinite F G a ∧
    mix 1 (ofInfinite F G a) = 1 := by
  rw [mix, mix, infinite_ofInfinite, finite_ofInfinite, map_one, map_one,
    ← ofInfinite_eq_pair, ← ofInfinite_eq_pair, map_one]
  exact ⟨rfl, rfl⟩

private theorem mixFin (b : Af) : mix (ofFinite F G b) 1 = 1 ∧
    mix 1 (ofFinite F G b) = ofFinite F G b := by
  rw [mix, mix, infinite_ofFinite, finite_ofFinite, map_one, map_one,
    ← ofFinite_eq_pair, ← ofFinite_eq_pair, map_one]
  exact ⟨rfl, rfl⟩

private theorem mixInl (w : InfinitePlace F) (x y : A) :
    atPlace F G (.inl w) (mix x y) = atPlace F G (.inl w) x := by
  change atInfinitePlace F G w (mix x y) = atInfinitePlace F G w x
  rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite, mix, infinite_pair]

private theorem mixInr (p : P) (x y : A) : evalAt p (mix x y) = evalAt p y := by
  change atFinitePlace F G p (mix x y) = atFinitePlace F G p y
  rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, mix, finite_pair]

private theorem mixCont : Continuous (fun p : A × A => mix p.1 p.2) := by
  have h : Continuous fun p : A × A => (infinite F G p.1, finite F G p.2) :=
    ((infinite F G).continuous.comp continuous_fst).prodMk
      ((finite F G).continuous.comp continuous_snd)
  have hc := (continuous_pair F G).comp h
  exact hc

private theorem mixAtCont (a b : A → A) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => mix (a x) (b x) := by
  have h := (mixCont (F := F) (G := G)).comp (ha.prodMk hb)
  exact h

private def mixed (f g : A → ℂ) (y t : A) : ℂ := f (mix t y) * g (mix 1 t)

private theorem mixedCompact (hd : D.SeparatedInfinity) {f g : A → ℂ}
    (hf : D.CompactMod f) (hg : D.CompactMod g) (y : A) : D.CompactMod (mixed f g y) := by
  obtain ⟨C, hC, hc⟩ := hf
  obtain ⟨E, hE, he⟩ := hg
  refine ⟨_, (hC.prod hE).image mixCont, ?_⟩
  intro t ht
  obtain ⟨a, ha, z, hz⟩ := hc (mix t y) (left_ne_zero_of_mul ht)
  obtain ⟨b, hb, w, hw⟩ := he (mix 1 t) (right_ne_zero_of_mul ht)
  refine ⟨_, ⟨(a,b), ⟨ha,hb⟩, rfl⟩, ⟨_, hd.centre z w⟩, ?_⟩
  change mix a b * mix z.val w.val = t
  rw [← mixMul, hz, hw]
  simp only [mix, infinite_pair, finite_pair, pair_projections]

private theorem mixedCentral (hd : D.SeparatedInfinity) (f g : H) (y t : A) (z : D.X) :
    mixed f.val g.val y (t * z.val) = mixed f.val g.val y t * ((D.χ z)⁻¹ : ℂˣ).val := by
  let a : D.X := ⟨_, hd.centre z 1⟩
  let b : D.X := ⟨_, hd.centre 1 z⟩
  have hab : a * b = z := by
    apply Subtype.ext
    change mix z.val 1 * mix 1 z.val = z.val
    rw [← mixMul, mul_one, one_mul, mix, pair_projections]
  have ht := mixRight t y z.val
  unfold mixed
  rw [ht.1, ht.2]
  change f.val (mix t y * a.val) * g.val (mix 1 t * b.val) = _
  rw [f.property.1.2.2.1 _ a, g.property.1.2.2.1 _ b, ← hab, map_mul, mul_inv_rev]
  simp only [Units.val_mul]
  ring

private theorem mixedSymmetry (f g : H) (y : A) (w : Place F) (t u : A)
    (hu : atPlace F G w u = σ w (atPlace F G w t))
    (ho : ∀ r, r ≠ w → atPlace F G r u = atPlace F G r t) :
    mixed f.val g.val y u = mixed f.val g.val y t := by
  unfold mixed
  apply congrArg₂ (· * ·)
  · cases w with
    | inl w =>
      apply f.property.2 (.inl w)
      · rw [mixInl, mixInl, hu]
      · rintro (r|p) hr
        · rw [mixInl, mixInl, ho _ hr]
        · rw [mixInr, mixInr]
    | inr p =>
      apply congrArg f.val
      apply ext_atPlace F G
      rintro (r|q)
      · rw [mixInl, mixInl, ho _ (by simp)]
      · rw [mixInr, mixInr]
  · cases w with
    | inl w =>
      apply congrArg g.val
      apply ext_atPlace F G
      rintro (r|q)
      · rw [mixInl, mixInl]
      · rw [mixInr, mixInr, ho _ (by simp)]
    | inr p =>
      apply g.property.2 (.inr p)
      · rw [mixInr, mixInr, hu]
      · rintro (r|q) hr
        · rw [mixInl, mixInl]
        · rw [mixInr, mixInr, ho _ hr]

private theorem mixedSmooth (f g : H) (y : A) : IsAdelicSmoothFunction F G (mixed f.val g.val y) := by
  obtain ⟨hf, hinf, _⟩ := f.property.1.1
  obtain ⟨hg, _, V, hV, hgv⟩ := g.property.1.1
  have h₁ := hf.comp (mixAtCont id (fun _ => y) continuous_id continuous_const)
  have h₂ := hg.comp (mixAtCont (fun _ => 1) id continuous_const continuous_id)
  refine ⟨h₁.mul h₂, ?_, V, hV, ?_⟩
  · intro b
    have he : functionInfiniteSlice F G (mixed f.val g.val y) b =
        g.val (ofFinite F G b) • functionInfiniteSlice F G f.val (finite F G y) := by
      funext a
      simp only [functionInfiniteSlice, mixed, mix, infinite_pair, finite_pair, map_one,
        ofFinite_eq_pair, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ (hinf _)
  · intro k hk t
    have h := mixRight t y (ofFinite F G k)
    rw [mixed, h.1, h.2, (mixFin k).1, (mixFin k).2, mul_one, hgv k hk]
    rfl

private theorem mixedBound (hd : D.SeparatedInfinity) (b c : D.Bound) {f g : A → ℂ}
    (hf : D.HasBound b f) (hg : D.HasBound c g) (y : A) :
    D.HasBound ⟨b.coeff, b.finite, c.level, c.4⟩ (mixed f g y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have he : (fun k : D.K => mixed f g y ((ofInfinite F G k.val)⁻¹ * t)) =
        g (mix 1 t) • (fun k : D.K => f ((ofInfinite F G k.val)⁻¹ * mix t y)) := by
      funext k
      have h := mixLeft t y (ofInfinite F G k.val⁻¹)
      rw [mixed, ← map_inv, h.1, h.2, (mixInf _).1, (mixInf _).2, one_mul]
      simp only [map_inv, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ (hf.1 _)
  · intro t
    have he : (fun k : D.K => mixed f g y (t * D.θ (ofInfinite F G k.val))) =
        g (mix 1 t) • (fun k : D.K => f (mix t y * D.θ (ofInfinite F G k.val))) := by
      funext k
      have h := mixRight t y (D.θ (ofInfinite F G k.val))
      have h₁ := hd.twist (ofInfinite F G k.val) 1
      have h₂ := hd.twist 1 (ofInfinite F G k.val)
      rw [(mixInf _).1, map_one] at h₁
      rw [(mixInf _).2, map_one] at h₂
      rw [mixed, h.1, h.2, ← h₁, ← h₂, mul_one, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ (hf.2.1 _)
  · intro k hk t
    have h := mixLeft t y (ofFinite F G k)
    rw [mixed, h.1, h.2, (mixFin k).1, (mixFin k).2, one_mul, hg.2.2.1 k hk]
    rfl
  · intro k hk t
    have h := mixRight t y (D.θ (ofFinite F G k))
    have h₁ := hd.twist (ofFinite F G k) 1
    have h₂ := hd.twist 1 (ofFinite F G k)
    rw [(mixFin k).1, map_one] at h₁
    rw [(mixFin k).2, map_one] at h₂
    rw [mixed, h.1, h.2, ← h₁, ← h₂, mul_one, hg.2.2.2 k hk]
    rfl

private theorem mixedSpace (hd : D.SeparatedInfinity) (f g : H) (y : A) :
    mixed f.val g.val y ∈ H := by
  obtain ⟨b, hb⟩ := f.property.1.2.2.2
  obtain ⟨c, hc⟩ := g.property.1.2.2.2
  exact ⟨⟨mixedSmooth f g y, mixedCompact hd f.property.1.2.1 g.property.1.2.1 y,
    mixedCentral hd f g y, _, mixedBound hd b c hb hc y⟩, mixedSymmetry f g y⟩

private theorem infiniteProduct (hd : D.SeparatedInfinity) (g : H)
    (u : Ai → ℂ) (hu : u ∈ D.infiniteTests σ) :
    (fun x => u (infinite F G x) * g.val (mix 1 x)) ∈ H := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, b, rfl⟩ := hu
    have h := mixedSpace hd f g (ofFinite F G b)
    change (fun x => f.val (mix x (ofFinite F G b)) * g.val (mix 1 x)) ∈ H at h
    simpa only [mix, finite_ofFinite] using h
  | zero =>
    simp only [Pi.zero_apply, zero_mul]
    exact (D.symmetric σ).zero_mem
  | add a b _ _ ha hb =>
    simpa only [Pi.add_def, add_mul] using (D.symmetric σ).add_mem ha hb
  | smul c a _ ha =>
    simpa only [Pi.smul_def, smul_mul_assoc] using (D.symmetric σ).smul_mem c ha

variable {L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))}
  {S : Finset (FinitePlace F)} {u : D.infiniteTests σ}
  {v : ∀ p : FinitePlace F, D.localTests σ (.inr p)}

private theorem cancelScale {c : ℂ} (hc : c ≠ 0) {f : A → ℂ} (h : c • f ∈ H) : f ∈ H := by
  simpa only [inv_smul_smul₀ hc] using (D.symmetric σ).smul_mem c⁻¹ h

private theorem changeInfinite (hd : D.SeparatedInfinity) (hu : u.val 1 ≠ 0)
    (hg : D.restricted σ L S u v ∈ H) (a : D.infiniteTests σ) : D.restricted σ L S a v ∈ H := by
  have h := infiniteProduct hd (⟨_,hg⟩ : H) a.val a.property
  apply cancelScale hu
  have he : (fun x => a.val (infinite F G x) * D.restricted σ L S u v (mix 1 x)) =
      u.val 1 • D.restricted σ L S a v := by
    funext x
    have ho := outsideValue_congr D L S (x := mix 1 x) (y := x) (fun p _ => mixInr p _ _)
    have hi : infinite F G (mix (1 : A) x) = 1 := by rw [mix, infinite_pair, map_one]
    simp only [restricted, hi, mixInr, ho, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← he]
  exact h

private theorem infAway (p : P) (x : A) :
    infinite F G (awayPart (.inr p) x).val = infinite F G x := by
  have h := ofFinite_finite_of_atPlace_inl (g := ofPlace F G (.inr p) (evalAt p x))
    (fun w => atPlace_ofPlace_of_ne F G _ _ (by simp) _)
  have hi := (congrArg (infinite F G) h.symm).trans (infinite_ofFinite _ _ _)
  simp only [awayPart, map_mul, map_inv, hi, inv_one, one_mul]

private theorem finiteAway {q p : P} (h : q ≠ p) (x : A) :
    evalAt q (awayPart (.inr p) x).val = evalAt q x := by
  have hn : (Sum.inr q : Place F) ≠ Sum.inr p := by simpa using h
  simp only [awayPart, map_mul, map_inv, atPlace_ofPlace_of_ne F G _ _ hn, inv_one, one_mul]

private theorem changeFinite {p : P} (hp : p ∈ S) (hd : D.Splits σ (.inr p))
    (hv : (v p).val 1 ≠ 0) (hg : D.restricted σ L S u v ∈ H)
    (w : ∀ q : P, D.localTests σ (.inr q)) (hw : ∀ q ∈ S, q ≠ p → v q = w q) :
    D.restricted σ L S u w ∈ H := by
  let g : H := ⟨_,hg⟩
  let b := fun y : awayKernel F G {Sum.inr p} => g.val y.val
  have hb : b ∈ D.awayTests σ (.inr p) := by
    refine Submodule.subset_span ⟨g, 1, ?_⟩
    funext y
    rw [map_one, one_mul]
  have he : multiplyAt (.inr p) (w p).val b = (v p).val 1 • D.restricted σ L S u w := by
    funext x
    let t := (awayPart (.inr p) x).val
    have hout : D.outsideValue L S t = D.outsideValue L S x :=
      outsideValue_congr D L S fun q hq => finiteAway (q := q) (p := p) (fun he => hq (he.symm ▸ hp)) x
    have hone : evalAt p t = 1 := (awayPart (.inr p) x).property _ (Finset.mem_singleton_self _)
    have hprod : (∏ q ∈ S.erase p, (v q).val (evalAt q t)) =
        ∏ q ∈ S.erase p, (w q).val (evalAt q x) := by
      apply Finset.prod_congr rfl
      intro q hq
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hq
      rw [hw q hm hn, show evalAt q t = evalAt q x from finiteAway hn x]
    change (w p).val (evalAt p x) * D.restricted σ L S u v t =
      (v p).val 1 * D.restricted σ L S u w x
    have hi : infinite F G t = infinite F G x := infAway p x
    rw [restricted, restricted, hi, hout,
      ← Finset.mul_prod_erase S (fun q => (v q).val (evalAt q t)) hp,
      ← Finset.mul_prod_erase S (fun q => (w q).val (evalAt q x)) hp, hone, hprod]
    ring
  apply cancelScale hv
  rw [← he]
  exact hd _ (w p).property b hb

private theorem changeAll (hd : ∀ p : P, D.Splits σ (.inr p))
    (hv : ∀ p ∈ S, (v p).val 1 ≠ 0) (hg : D.restricted σ L S u v ∈ H)
    (T : Finset P) (hT : T ⊆ S) (w : ∀ q : P, D.localTests σ (.inr q))
    (hw : ∀ q ∈ S, q ∉ T → v q = w q) : D.restricted σ L S u w ∈ H := by
  induction T using Finset.induction_on generalizing w with
  | empty =>
    have he : D.restricted σ L S u v = D.restricted σ L S u w := by
      funext x
      have heq : (∏ q ∈ S, (v q).val (evalAt q x)) = ∏ q ∈ S, (w q).val (evalAt q x) := by
        apply Finset.prod_congr rfl
        intro q hq
        rw [hw q hq (by simp)]
      rw [restricted, restricted, heq]
    exact he ▸ hg
  | @insert p T hp ih =>
    have hm := hT (Finset.mem_insert_self p T)
    have hb := ih (fun _ hq => hT (Finset.mem_insert_of_mem hq)) (Function.update w p (v p)) (by
      intro q hq hn
      by_cases he : q = p
      · subst q; rw [Function.update_self]
      · rw [Function.update_of_ne he, hw q hq (by simp [he, hn])])
    apply changeFinite hm (hd p) _ hb w (fun q _ h => Function.update_of_ne h _ _)
    rw [Function.update_self]
    exact hv p hm

private theorem nonzeroProduct (f : H) (hf : f.val 1 ≠ 0) (h : f ∈ Submodule.span ℂ (D.products σ L S)) :
    ∃ g ∈ D.products σ L S, g.val 1 ≠ 0 := by
  by_contra! he
  apply hf
  clear hf
  induction h using Submodule.span_induction with
  | mem g hg => exact he g hg
  | zero => rfl
  | add g k _ _ hg hk =>
    change g.val 1 + k.val 1 = 0
    rw [hg, hk, zero_add]
  | smul c g _ hg =>
    change c * g.val 1 = 0
    rw [hg, mul_zero]

end HeckeData

open HeckeData

theorem heckeAssembly : HeckeAssemblyStatement := by
  intro ht hfs hp hl hr F _ _ G _ D σ L hL hc hd hs hf
  obtain ⟨f,hf⟩ := hf
  have hi : ∀ z : D.X, ofInfinite F G (infinite F G z.val) ∈ D.X := by
    intro z
    have h : mix z.val 1 ∈ D.X := hd.centre z 1
    rwa [mix, map_one, ← ofInfinite_eq_pair] at h
  obtain ⟨V,hV⟩ := hr ht hfs hp hl D σ L hL hc hi hs f
  refine ⟨V, fun S hS a w => ?_⟩
  obtain ⟨g, ⟨u,v,he⟩, hg⟩ := nonzeroProduct f hf (hV S hS)
  have hmem := g.property
  rw [he] at hg hmem
  simp only [restricted, map_one] at hg
  have h := left_ne_zero_of_mul hg
  apply changeInfinite hd (left_ne_zero_of_mul h)
  refine changeAll (fun p => (hfs ht D σ p (hs p)).1) ?_ hmem S (Finset.Subset.refl _)
    w (fun q hq hn => (hn hq).elim)
  exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h))

end Langlands.Stabilization.Global
