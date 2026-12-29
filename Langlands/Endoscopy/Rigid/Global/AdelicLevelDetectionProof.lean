import Langlands.Endoscopy.Rigid.Global.AdelicLevelInterpolation
import Langlands.Endoscopy.Rigid.Global.AdelicLevelTransport

/-! # Local detection in adelic degree two for the rigid resolution -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.AdelicLevel

open Galois Resolution GeometricAdeles

universe u

namespace Detection

open Interpolation

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "Ā" => GeometricAdeles F
local notation "Q" => j.level.Quot

section Lattice

variable {B : Type u} [AddCommGroup B]

/-- Apply a multiplicative endomorphism to the character values. -/
def post {K : Type u} [CommRing K] (r : Kˣ →* Kˣ) : Points B K →* Points B K where
  toFun p := r.comp (show Multiplicative B →* Kˣ from p)
  map_one' := Points.ext fun _ => r.map_one
  map_mul' p q := Points.ext fun x => r.map_mul (p.eval x) (q.eval x)

theorem post_eval {K : Type u} [CommRing K] (r : Kˣ →* Kˣ) (p : Points B K) (x : B) :
    (post r p).eval x = r (p.eval x) := rfl

variable (ι) (ρ : Gal(AlgebraicClosure F/F) →* Module.End ℤ B)

private theorem coord_eval (v : Place F) (x : Γ) (p : Points B Ā) (a : B) :
    letI := Points.adelicAction ρ
    (Points.specialize ι v (x • p)).eval (ρ x a) = evaluateUnit ι v x (p.eval a) := by
  change evaluateUnit ι v 1 (actUnits x (p.eval (ρ x⁻¹ (ρ x a)))) = _
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    evaluateUnit_actUnits, one_mul]

private theorem coord_ext {p q : Points B Ā} :
    letI := Points.adelicAction ρ
    (∀ v (x : Γ), Points.specialize ι v (x • p) = Points.specialize ι v (x • q)) → p = q := by
  let := Points.adelicAction ρ
  intro h
  refine Points.ext fun a => ext_units ι fun v x => ?_
  rw [← coord_eval ι ρ v x p a, ← coord_eval ι ρ v x q a, h]

variable {ι} {R : ∀ v : Place F, (Ω v)ˣ →* (Ω v)ˣ}

private theorem glue_points (hr : Glues ι j R)
    (hρ : ∀ g ∈ j.level.subgroup, ρ g = 1)
    (z : ∀ v : Place F, Γ → Points B (Ω v))
    (he : ∀ v (σ : D v) x, letI := Points.localAction ι v ρ
                           σ • z v x = z v (decomp ι v σ * x))
    (hf : ∀ v x y, j.quotient x = j.quotient y → z v x = z v y) :
    letI := Points.adelicAction ρ
    ∃ p : Points B Ā, ∀ v (x : Γ), Points.specialize ι v (x • p) = post (R v) (z v x) := by
  let := Points.adelicAction ρ
  let f (a : B) (v : Place F) (x : Γ) := (z v x).eval (ρ x a)
  have h1 (a : B) (v) (σ : D v) (x : Γ) : σ • f a v x = f a v (decomp ι v σ * x) := by
    let := Points.localAction ι v ρ
    unfold f
    rw [← he v σ x]
    change _ = σ • (z v x).eval (ρ (decomp ι v σ)⁻¹ (ρ (decomp ι v σ * x) a))
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]
  have h2 (a : B) (v) (x y : Γ) (e : j.quotient x = j.quotient y) : f a v x = f a v y := by
    have hxy : ρ y = ρ x := by
      have h := hρ (x⁻¹ * y) (QuotientGroup.eq.mp e)
      calc
        _ = ρ (x * (x⁻¹ * y)) := by rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul, h, mul_one]
    unfold f
    rw [hf v x y e, hxy]
  choose p hp using fun a => hr (f a) (h1 a) (h2 a)
  have mul (a b : B) : p (a + b) = p a * p b := by
    apply ext_units ι
    intro v x
    rw [map_mul, hp, hp, hp]
    simp only [f, map_add, Points.eval_add, map_mul]
  let q : Multiplicative B →* Āˣ :=
    { toFun := fun a => p a.toAdd
      map_one' := by
        have h := mul 0 0
        rw [zero_add] at h
        exact left_eq_mul.mp h
      map_mul' := fun a b => mul a.toAdd b.toAdd }
  refine ⟨q, fun v x => Points.ext fun y => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, ρ x a = y :=
    ⟨ρ x⁻¹ y, by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  rw [coord_eval ι ρ]
  exact hp a v x

end Lattice

section Preserve

variable (c : Cocycle ι i) (hj : Factors c j)

include hj in
private theorem preserve : ∃ R : ∀ v : Place F, (Ω v)ˣ →* (Ω v)ˣ,
    Glues ι j R ∧
    (∀ v (x : Γ) g h, post (R v) (Points.specialize ι v (x • c.a (g,h))) =
      Points.specialize ι v (x • c.a (g,h))) ∧
    ∀ v (x : Γ) g, post (R v) (Points.specialize ι v (x • c.b g)) =
      Points.specialize ι v (x • c.b g) := by
  obtain ⟨s, hs⟩ := (show Function.Surjective j.quotient from QuotientGroup.mk_surjective).hasRightInverse
  let e := Module.Free.chooseBasis ℤ (Y ι i)
  let f := Module.Free.chooseBasis ℤ (X ι i)
  let I := Q × Q × Q × Module.Free.ChooseBasisIndex ℤ (Y ι i)
  let J := Q × Q × Module.Free.ChooseBasisIndex ℤ (X ι i)
  let z : I ⊕ J → Āˣ
    | .inl (x,g,h,k) => (s x • c.a (s g, s h)).eval (e k)
    | .inr (x,g,k) => (s x • c.b (s g)).eval (f k)
  have hz : ∀ a, ∀ n ∈ j.level.subgroup, actUnits n (z a) = z a := by
    rintro (⟨x,g,h,k⟩|⟨x,g,k⟩) n hn
    · have hn' : j.quotient n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
      have h1 : n • (s x • c.a (s g, s h)) = s x • c.a (s g, s h) := by
        rw [← mul_smul]
        exact hj.first (by rw [map_mul, hn', one_mul]) rfl rfl
      have h2 := congrArg (fun p : AdelicT ι i => p.eval (e k)) h1
      rw [smul_T_eval, actY_of_mem ι i (i.level.subgroup.inv_mem (hj.sub hn)), Module.End.one_apply] at h2
      exact h2
    · have hn' : j.quotient n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
      have h1 : n • (s x • c.b (s g)) = s x • c.b (s g) := by
        rw [← mul_smul]
        exact hj.second (by rw [map_mul, hn', one_mul]) rfl
      have h2 := congrArg (fun p : AdelicU ι i => p.eval (f k)) h1
      rw [smul_U_eval, actX_of_mem ι i (i.level.subgroup.inv_mem (hj.sub hn)), Module.End.one_apply] at h2
      exact h2
  obtain ⟨R, hr, hx⟩ := exists_glue ι j z hz
  refine ⟨R, hr, ?_, ?_⟩
  · intro v x g h
    rw [← hj.first (hs (j.quotient x)) (hs (j.quotient g)) (hs (j.quotient h))]
    exact basis_ext e fun k => hx v (.inl (j.quotient x,j.quotient g,j.quotient h,k))
  · intro v x g
    rw [← hj.second (hs (j.quotient x)) (hs (j.quotient g))]
    exact basis_ext f fun k => hx v (.inr (j.quotient x,j.quotient g,k))

include hj in
private theorem assemble (z : ∀ v, Coordinates v c j) :
    ∃ t : Γ → AdelicT ι i, ∃ u : AdelicU ι i, Continuous t ∧
      (∀ g h, c.a (g,h) * t (g*h) = t g * (g • t h)) ∧
      ∀ g, c.b g * (g • u) = isogeny ι i Ā (t g) * u := by
  obtain ⟨R, hr, ha, hb⟩ := preserve c hj
  choose t ht using fun g => glue_points (actY ι i) hr (fun _ hn => actY_of_mem ι i (hj.sub hn))
    (fun v => (z v).first g) (fun v => (z v).first_equiv g)
    (fun v _ _ h => (z v).first_eq rfl h)
  obtain ⟨u, hu⟩ := glue_points (actX ι i) hr (fun _ hn => actX_of_mem ι i (hj.sub hn))
    (fun v => (z v).second) (fun v => (z v).second_equiv)
    (fun v _ _ h => (z v).second_eq h)
  refine ⟨t, u, ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := (show Function.Surjective j.quotient from QuotientGroup.mk_surjective).hasRightInverse
    have he : t = fun g => t (s (j.quotient g)) := by
      funext g
      apply coord_ext ι (actY ι i)
      intro v x
      rw [ht, ht, (z v).first_eq (hs _).symm (x := x) rfl]
    rw [he]
    exact (j.locallyConstant_quotient.comp (fun q => t (s q))).continuous
  · intro g h
    apply coord_ext ι (actY ι i)
    intro v x
    rw [smul_mul', smul_mul', ← mul_smul, map_mul, map_mul, ht, ht, ht,
      ← ha v x g h, ← map_mul, (z v).boundary, map_mul]
  · intro g
    apply coord_ext ι (actX ι i)
    intro v x
    rw [smul_mul', smul_mul', ← mul_smul, ← isogeny_smul, map_mul, map_mul, hu, hu,
      ← hb v x g, ← map_mul, (z v).comparison, map_mul]
    change isogeny ι i (Ω v) (post (R v) ((z v).first g x)) * _ =
      isogeny ι i (Ω v) (Points.specialize ι v (x • t g)) * _
    rw [ht]

end Preserve

private def ratio (c d : Cocycle ι i) : Cocycle ι i where
  a p := c.a p / d.a p
  b g := c.b g / d.b g
  continuous_a := c.continuous_a.div' d.continuous_a
  continuous_b := c.continuous_b.div' d.continuous_b
  closed g h k := by
    rw [div_mul_div_comm, c.closed, d.closed, smul_div', div_mul_div_comm]
  compatible g h := by
    rw [map_div, div_mul_div_comm, c.compatible, d.compatible, smul_div', div_mul_div_comm]

private theorem ratio_eq {G : Type*} [CommGroup G] {x y a b : G} :
    x / y * a = b ↔ x * a = b * y := by rw [div_mul_eq_mul_div, div_eq_iff_eq_mul]

private theorem local_coords (c d : Cocycle ι i) (hj : Factors (ratio c d) j)
    (v : Place F) (w : LocalChange v c d) : Nonempty (Coordinates v (ratio c d) j) := by
  refine coordinates v (ratio c d) hj w.t w.continuous_t ?_ w.u ?_
  · intro σ τ
    simp only [a, ratio, map_div]
    exact ratio_eq.mpr (w.first σ τ)
  · intro σ
    simp only [b, ratio, map_div]
    exact ratio_eq.mpr (w.second σ)

theorem change (c d : Cocycle ι i) (h : ∀ v : Place F, Nonempty (LocalChange v c d)) :
    Nonempty (Change c d) := by
  obtain ⟨j, hj⟩ := exists_factors (ratio c d)
  let z (v : Place F) := Classical.choice (local_coords c d hj v (Classical.choice (h v)))
  obtain ⟨t, u, ht, h1, h2⟩ := assemble (ratio c d) hj z
  exact ⟨⟨t, u, ht, fun g k => ratio_eq.mp (h1 g k), fun g => ratio_eq.mp (h2 g)⟩⟩

end Detection

/-- Local detection for the finite resolution, in degree two. -/
theorem detection : DetectionStatement.{u} := by
  intro F _ _ ι i c d h
  exact Cocycle.toClass_eq_iff.mpr (Detection.change c d h)

end Langlands.Endoscopy.Rigid.Global.AdelicLevel
