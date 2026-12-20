import Langlands.Endoscopy.Tempered.InducedDiagonalStatement
import Langlands.Endoscopy.Tempered.WeylRestrictionProof

/-! # Diagonal blocks and trace of the induced normalized map on an open subgroup -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Filter MeasureTheory GenericIntertwining BaseChange
open scoped _root_.Topology

universe g v i

/-- Over an open subgroup `H` with `G = P H`, the diagonal blocks of the full self-map are
the connected self-maps, or zero, and its twisted distribution on `H` is their sum. -/
theorem inducedDiagonal : InducedDiagonalStatement.{g, v, i} := by
  intro G _ _ _ _ _ H _ _ _ _ _ μH _ P Q w u e _ hPH hu hue _ _ μ ν q hμ hq
    V _ _ I _ X _ _ π σ R T K L s S r hS hsS h0S hr hP hQ hσ hcof hKH hKL hlift
    inc proj j k hsum hpi hoff hsm hj hk A B hB F C
  classical
  -- A section on `H` is determined by its values.
  have extQ : ∀ d {a a' : Q.sections (σ d 0)},
      (∀ h : H, Q.eval (σ d 0) a h = Q.eval (σ d 0) a' h) → a = a' :=
    fun d a a' h => Subtype.ext (Subtype.ext (funext h))
  -- A section on `G = P H` is determined by its values on `H`.
  have extP : ∀ {f f' : P.sections (π 0)},
      (∀ h : H, P.eval (π 0) f h = P.eval (π 0) f' h) → f = f' := by
    intro f f' hff
    apply Subtype.ext
    apply Subtype.ext
    funext x
    obtain ⟨a, b, rfl⟩ := hPH x
    have h1 := (Representation.mem_coindV _ _ _).1 f.1.2 a b
    have h2 := (Representation.mem_coindV _ _ _).1 f'.1.2 a b
    change f.1.1 (P.P.subtype a * b) = f'.1.1 (P.P.subtype a * b)
    rw [h1, h2]
    exact congrArg _ (hff b)
  -- The normalized output of an included connected section takes values in its summand.
  have hout : ∀ d (a₀ : Q.sections (σ d 0)) (h : H),
      P.eval (w.act (π 0)) (R 0 (j d 0 a₀)) h =
        inc d (Q.eval (u.act (σ d 0)) (T d 0 a₀) h) := by
    intro d a₀ h
    obtain ⟨a, ha0, ha⟩ := hlift d a₀
    subst ha0
    have hf : Flat P K π (fun z => j d z (a z)) := by
      intro z x hx
      have hxH : x ∈ H := hKH hx
      have hxL : (⟨x, hxH⟩ : H) ∈ L := hKL (Subgroup.mem_subgroupOf.2 hx)
      have h1 := hj d z (a z) ⟨x, hxH⟩
      have h2 := hj d 0 (a 0) ⟨x, hxH⟩
      change P.eval (π z) (j d z (a z)) x = P.eval (π 0) (j d 0 (a 0)) x
      exact h1.trans ((congrArg (inc d) (ha z _ hxL)).trans h2.symm)
    -- On the diagonal, compare with the connected family `a`.
    have hdd : proj d (P.eval (w.act (π 0)) (R 0 (j d 0 (a 0))) h) =
        Q.eval (u.act (σ d 0)) (T d 0 (a 0)) h := by
      refine (weylRestriction.{g, g, v, v} P Q w u H.subtype e hu hue μ ν q hμ hq
        π (σ d) R (T d) K L s S r hS hsS h0S hr hP (hQ d) (hσ d) hcof (proj d) (hsm d)
        (fun z => j d z (a z)) a h h hf ha (Eventually.of_forall fun z y => ?_)).1
      rw [show (H.subtype y : G) * h = ((y * h : H) : G) from rfl, hj, hpi]
    -- Off the diagonal, compare with the zero family.
    have hbd : ∀ b, b ≠ d → proj b (P.eval (w.act (π 0)) (R 0 (j d 0 (a 0))) h) = 0 := by
      intro b hb
      have hz := (weylRestriction.{g, g, v, v} P Q w u H.subtype e hu hue μ ν q hμ hq
        π (σ b) R (T b) K L s S r hS hsS h0S hr hP (hQ b) (hσ b) hcof (proj b) (hsm b)
        (fun z => j d z (a z)) (fun _ => 0) h h hf (fun _ _ _ => rfl)
        (Eventually.of_forall fun z y => ?_)).1
      · rw [hz, map_zero]
        rfl
      · rw [show (H.subtype y : G) * h = ((y * h : H) : G) from rfl, hj,
          hoff d b (Ne.symm hb)]
        rfl
    calc P.eval (w.act (π 0)) (R 0 (j d 0 (a 0))) h
        = (∑ b, inc b ∘ₗ proj b) (P.eval (w.act (π 0)) (R 0 (j d 0 (a 0))) h) := by
          rw [hsum]
          rfl
      _ = ∑ b, inc b (proj b (P.eval (w.act (π 0)) (R 0 (j d 0 (a 0))) h)) := by
          rw [LinearMap.sum_apply]
          rfl
      _ = inc d (Q.eval (u.act (σ d 0)) (T d 0 (a 0)) h) := by
          rw [Finset.sum_eq_single d]
          · rw [hdd]
          · intro b _ hb
            rw [hbd b hb, map_zero]
          · intro hd
            exact absurd (Finset.mem_univ d) hd
  -- The diagonal blocks.
  have hdiag : ∀ d, (k d).toLinearMap ∘ₗ F ∘ₗ (j d 0).toLinearMap = C d := by
    intro d
    apply LinearMap.ext
    intro a₀
    apply extQ d
    intro h
    change Q.eval (σ d 0) (k d (w.selfMap (π 0) (R 0) A (j d 0 a₀))) h =
      Q.eval (σ d 0) (diagonalSelfMap u (σ d 0) (T d 0) (B d) a₀) h
    rw [hk]
    change proj d (A (P.eval (w.act (π 0)) (R 0 (j d 0 a₀)) h)) = _
    rw [hout]
    have hBd := LinearMap.congr_fun (hB d) (Q.eval (u.act (σ d 0)) (T d 0 a₀) h)
    change proj d (A (inc d _)) = _ at hBd
    rw [hBd]
    unfold diagonalSelfMap
    cases B d with
    | none => rfl
    | some b => rfl
  refine ⟨hdiag, fun hπ hσa => ?_⟩
  -- The induced resolution of the identity, checked on `H`.
  have hres : ∑ d, (j d 0).toLinearMap ∘ₗ (k d).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro f
    apply extP
    intro y
    let ev : P.sections (π 0) →ₗ[ℂ] V :=
      { toFun := fun f => P.eval (π 0) f y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change ev ((∑ d, (j d 0).toLinearMap ∘ₗ (k d).toLinearMap) f) = P.eval (π 0) f y
    rw [LinearMap.sum_apply, map_sum]
    change ∑ d, P.eval (π 0) (j d 0 (k d f)) y = _
    simp_rw [hj, hk]
    have h := LinearMap.congr_fun hsum (P.eval (π 0) f y)
    rw [LinearMap.sum_apply] at h
    exact h
  rw [twistedDistribution_eq_sum_diagonal μH ((P.ind (π 0)).comp H.subtype) hπ
    (fun d => Q.ind (σ d 0)) hσa (fun d => j d 0) k hres F]
  exact Finset.sum_congr rfl fun d _ => by rw [hdiag d]

end Langlands.Endoscopy.Tempered
