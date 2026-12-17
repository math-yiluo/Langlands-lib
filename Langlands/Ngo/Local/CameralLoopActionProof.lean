import Langlands.Ngo.Local.CameralLoopAction
import Langlands.Ngo.Local.FixedWeilDescentProof
import Langlands.Ngo.GoodCharacteristicProof

/-! # Descent of the semilinear action to generic points and loops -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.ConnectedCentreDatum Multiplicative

universe u v r t

private theorem reverseCompatibility {F L I X : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (θ : I → (L ≃ₐ[F] L)) (hθ : Function.Surjective θ)
    (α : I → X → X) (ha : ∀ i j, θ i = θ j → ∀ x, α i x = α j x)
    (φ : L → L) (hs : Function.Surjective φ) (b : X → X)
    (h : ∀ j, ∃ i, (∀ z, φ (θ i z) = θ j (φ z)) ∧ ∀ x, b (α j x) = α i (b x)) :
    ∀ i, ∃ j, (∀ z, φ (θ i z) = θ j (φ z)) ∧ ∀ x, b (α j x) = α i (b x) := by
  choose t ht hb using h
  let f : (L ≃ₐ[F] L) → (L ≃ₐ[F] L) := fun g => θ (t (Function.surjInv hθ g))
  have hf (g : L ≃ₐ[F] L) (z) : φ (f g z) = g (φ z) := by
    change φ (θ (t (Function.surjInv hθ g)) z) = _
    rw [ht, Function.surjInv_eq hθ]
  have hi : Function.Injective f := by
    intro g g' heq
    apply AlgEquiv.ext
    intro z
    obtain ⟨z, rfl⟩ := hs z
    rw [← hf, ← hf, heq]
  intro i
  obtain ⟨g, hg⟩ := Finite.surjective_of_injective hi (θ i)
  let j := Function.surjInv hθ g
  have hji : θ (t j) = θ i := hg
  refine ⟨j, fun z => ?_, fun x => (hb j x).trans (ha _ _ hji _)⟩
  rw [← hji, ht]

private theorem liftThroughRange {A B : Type*} [Group A] [Group B] (e : A →* B)
    (he : Function.Injective e) (σ : A → B) (h : ∀ x, σ x ∈ e.range)
    (h1 : σ 1 = 1) (hm : ∀ x y, σ (x * y) = σ x * σ y) :
    ∃ S : A →* A, ∀ x, e (S x) = σ x := by
  choose f hf using show ∀ x, ∃ y, e y = σ x from h
  refine ⟨⟨⟨f, he ?_⟩, fun x y => he ?_⟩, hf⟩
  · rw [hf, h1, map_one]
  · rw [hf, hm, map_mul, hf, hf]

set_option maxHeartbeats 600000 in
theorem cameralLoopAction : CameralLoopActionStatement.{u,v,r,t} := by
  intro K L _ _ _ _ _ _ _ D I _ θ π C _ _ _ ρ y hd hy hθ hπ φ b h Pts ev σ
  have : Finite D.datum.weylGroup := Langlands.Ngo.finite_weylGroup D.datum
  obtain ⟨hev, hrange, _⟩ := fixedWeilDescent ρ (characterAction D.datum) y θ π hd hy hθ hπ
  let α := characterRep D π
  have hdesc (p : Multiplicative D.X →* Lˣ) : p ∈ ev.range ↔
      ∀ i x, (p (ofAdd (α i x)) : L) = θ i (p (ofAdd x)) := by
    rw [hrange]
    constructor
    · intro hp i x
      exact congrArg Units.val (hp i x)
    · intro hp i x
      exact Units.ext (hp i x)
  have hp (p : Pts) (i x) : (ev p (ofAdd (α i x)) : L) = θ i (ev p (ofAdd x)) :=
    (hdesc _).mp ⟨p, rfl⟩ i x
  have hr (p : Pts) : σ p ∈ ev.range := by
    apply (hdesc _).mpr
    intro i' x
    obtain ⟨i, hi, hb⟩ := h i'
    change φ (ev p (ofAdd (b (α i' x)))) = θ i' (φ (ev p (ofAdd (b x))))
    rw [show b (α i' x) = α i (b x) from hb x, hp, hi]
  obtain ⟨S, hS⟩ := liftThroughRange ev hev σ hr (by
    apply MonoidHom.ext
    intro x
    change Units.map φ.toMonoidHom (ev 1 _) = 1
    rw [map_one, MonoidHom.one_apply, map_one]) (by
    intro p p'
    apply MonoidHom.ext
    intro x
    change Units.map φ.toMonoidHom (ev (p * p') _) = _ * _
    rw [map_mul, MonoidHom.mul_apply, map_mul]
    rfl)
  refine ⟨S, hS, fun S' h' => funext fun x => hev ((h' x).trans (hS x).symm), ?_, ?_⟩
  · intro hφ hb
    have hα (i j) (hij : θ i = θ j) (x) : α i x = α j x := by
      have eq : π i = π j := by
        apply hy
        apply AlgHom.ext
        intro a
        exact (hπ i a).symm.trans ((congrArg (fun s => s (y a)) hij).trans (hπ j a))
      change characterAction D.datum (π i) x = characterAction D.datum (π j) x
      rw [eq]
    have hrev := reverseCompatibility θ hθ (fun i x => α i x) hα φ hφ.2 b h
    constructor
    · intro p p' heq
      apply hev
      apply MonoidHom.ext
      intro x
      obtain ⟨x', hx⟩ := hb.2 x.toAdd
      rw [← show ofAdd (b x') = x from congrArg ofAdd hx]
      apply Units.ext
      apply hφ.1
      have eq : σ p = σ p' := (hS p).symm.trans ((congrArg ev heq).trans (hS p'))
      exact congrArg (fun z => (z (ofAdd x') : L)) eq
    · intro p
      let a := Units.mapEquiv (MulEquiv.ofBijective φ hφ)
      let d := (AddEquiv.ofBijective b.toAddMonoidHom hb).toMultiplicative
      let q := a.symm.toMonoidHom.comp ((ev p).comp d.symm.toMonoidHom)
      have hq (x : D.X) : φ (q (ofAdd (b x))) = (ev p (ofAdd x) : L) := by
        change (a (a.symm (ev p (d.symm (d (ofAdd x))))) : L) = _
        rw [d.symm_apply_apply, a.apply_symm_apply]
      have hqr : q ∈ ev.range := by
        apply (hdesc _).mpr
        intro i x
        obtain ⟨j, hj, hbj⟩ := hrev i
        obtain ⟨x, rfl⟩ := hb.2 x
        apply hφ.1
        rw [← hbj, hq, hj, hq, hp]
      obtain ⟨p', hp'⟩ := hqr
      refine ⟨p', hev ?_⟩
      rw [hS]
      apply MonoidHom.ext
      intro x
      apply Units.ext
      change φ (ev p' (ofAdd (b x.toAdd))) = _
      rw [hp']
      exact hq _
  · intro J G i A l hl hi w₀
    let w := MulEquiv.ofBijective w₀ (hl.comp hi)
    let R := w.symm.toMonoidHom.comp (S.comp w₀)
    have hR (x) : w₀ (R x) = S (w₀ x) := w.apply_symm_apply _
    refine ⟨R, hR, ?_, fun hs => w.symm.bijective.comp (hs.comp w.bijective)⟩
    intro R' h'
    apply funext
    intro x
    apply (hl.comp hi).1
    apply hev
    change ev (w₀ (R' x)) = ev (w₀ (R x))
    rw [hR, hS, h']

end Langlands.Ngo.Local
