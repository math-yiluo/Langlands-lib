import Langlands.Endoscopy.Cover.RealEGroup
import Langlands.Endoscopy.Cover.RealKernelProof

/-! # The unique comparison preserving the distinguished lift -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Representation NormalizedTwoCocycle.Extension

universe u v

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [AddCommGroup M] (c : RealConjugation Γ) {ρ : Representation ℤ Γ M}
  (t : TwoCocycle ρ)

omit [DiscreteTopology Γ] in
/-- The type of a finite-order character represented by `t` is `t (σ, σ)`. -/
lemma realType_cocycle {n : ℕ} [NeZero n]
    (χ : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ) (ht : Represents ρ χ t) :
    realType ρ (realRestriction c ρ n χ) = lCocycle t (c.σ,c.σ) := by
  apply (AnalyticDual.character ρ).injective
  exact MonoidHom.ext fun m => realRestriction_eq c ρ χ t ht (.ofAdd (Coinvariants.mk ρ m.toAdd))

omit [TopologicalSpace Γ] [DiscreteTopology Γ] in
/-- The type of a character of the real kernel is fixed by the nontrivial element. -/
lemma realType_fixed {n : ℕ} (a : RealKernel ρ →* rootsOfUnity n ℂ) :
    c.σ • realType ρ a = realType ρ a := by
  apply (AnalyticDual.character ρ).injective
  refine MonoidHom.ext fun m => ?_
  change (a (.ofAdd (Coinvariants.mk ρ (ρ c.σ⁻¹ m.toAdd))) : ℂˣ) =
    (a (.ofAdd (Coinvariants.mk ρ m.toAdd)) : ℂˣ)
  rw [Coinvariants.mk_self_apply]

private theorem canonicalEGroup : IsRealEGroup c ρ (lCocycle t (c.σ,c.σ))
    (inl (lCocycle t)) (projection (lCocycle t)) (sectionMap (lCocycle t) c.σ) where
  exactSeq := lGroup_isSES t
  lift := rfl
  action := conjugate_inl _ _
  square := by
    rw [sq, sectionMap_mul, c.sq]
    exact mul_one _

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (i : AnalyticDual ρ →* E) (p : E →* Γ) (δ : E)

private theorem compareEGroup (h : IsRealEGroup c ρ (lCocycle t (c.σ,c.σ)) i p δ) :
    ∃! e : TorusLGroup t ≃ₜ* E, (∀ a, e (inl (lCocycle t) a) = i a) ∧
      (∀ x, p (e x) = projection (lCocycle t) x) ∧ e (sectionMap (lCocycle t) c.σ) = δ := by
  classical
  let s : Γ → E := fun g => if g = 1 then 1 else δ
  have s1 : s 1 = 1 := ite_eq_left rfl
  have sσ : s c.σ = δ := ite_eq_right c.ne
  have ps (g : Γ) : p (s g) = g := by
    rcases c.cases g with rfl | rfl
    · rw [s1, map_one]
    · rw [sσ, h.lift]
  have pi (a : AnalyticDual ρ) : p (i a) = 1 := (h.exactSeq.mulExact _).mpr ⟨a,rfl⟩
  have hs (g : Γ) (a : AnalyticDual ρ) : s g * i a = i (g • a) * s g := by
    rcases c.cases g with rfl | rfl
    · rw [s1, one_mul, one_smul, mul_one]
    · rw [sσ, ← h.action, inv_mul_cancel_right]
  have hm (g k : Γ) : s g * s k = i (lCocycle t (g,k)) * s (g * k) := by
    rcases c.cases g with rfl | rfl
    · simp [s1]
    rcases c.cases k with rfl | rfl
    · simp [s1]
    · rw [sσ, c.sq, s1, mul_one, ← sq, h.square]
  have hi := h.exactSeq.isClosedEmbedding.isEmbedding
  have hp := h.exactSeq.isOpenQuotientMap.continuous
  have hc : Continuous s := continuous_of_discreteTopology
  have hd (x : E) : ∃ a, i a = x * (s (p x))⁻¹ := by
    apply (h.exactSeq.mulExact _).mp
    rw [map_mul, map_inv, ps, mul_inv_cancel]
  choose a ha using hd
  have ca : Continuous a := hi.continuous_iff.mpr (by
    change Continuous (fun x => i (a x))
    simp only [ha]
    exact continuous_id.mul (hc.comp hp).inv)
  let e : TorusLGroup t ≃ₜ* E :=
    { toFun x := i x.left * s x.right
      invFun y := ⟨a y, p y⟩
      left_inv x := by
        apply NormalizedTwoCocycle.Extension.ext
        · apply hi.injective
          change i (a (i x.left * s x.right)) = i x.left
          rw [ha, map_mul, pi, ps, one_mul, mul_inv_cancel_right]
        · change p (i x.left * s x.right) = x.right
          rw [map_mul, pi, ps, one_mul]
      right_inv y := by
        change i (a y) * s (p y) = y
        rw [ha, inv_mul_cancel_right]
      map_mul' x y := by
        rw [mul_left, mul_right, map_mul, map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc (s x.right), hs, mul_assoc, hm]
      continuous_toFun := (hi.continuous.comp (continuous_left _)).mul
        (hc.comp (continuous_right _))
      continuous_invFun := continuous_induced_rng.mpr (ca.prodMk hp) }
  refine ⟨e, ⟨fun b => ?_, fun x => ?_, ?_⟩, ?_⟩
  · change i b * s 1 = i b
    rw [s1, mul_one]
  · change p (i x.left * s x.right) = x.right
    rw [map_mul, pi, ps, one_mul]
  · change i 1 * s c.σ = δ
    rw [map_one, one_mul, sσ]
  · rintro f ⟨fi, _, fδ⟩
    have fs (g : Γ) : f (sectionMap (lCocycle t) g) = s g := by
      rcases c.cases g with rfl | rfl
      · rw [s1]; exact map_one f
      · rw [sσ, fδ]
    refine ContinuousMulEquiv.ext fun x => ?_
    calc
      f x = f (inl (lCocycle t) x.left * sectionMap (lCocycle t) x.right) :=
        congrArg f (inl_mul_sectionMap _ x).symm
      _ = e x := by rw [map_mul, fi, fs]; rfl

/-- Kaletha, Proposition 2.9.3, dual-group part: the twisted L-group with its standard lift is
an E-group, and it has a unique isomorphism to every E-group of the same type that preserves
the extension and the distinguished lift. -/
theorem realEGroup : RealEGroupStatement.{u,v} := by
  intro Δ A _ _ _ _ d α n _ χ z hz
  dsimp only
  have he := realType_cocycle d z χ hz
  have htop := (lGroupAt z (ContinuousMonoidHom.id Δ) (IsLocallyConstant.of_discrete α)).1
  refine ⟨he, realType_fixed d _, htop, ?_, ?_⟩
  · rw [he]
    exact canonicalEGroup d z
  · intro X _ _ _ j r y hy
    rw [he] at hy
    exact compareEGroup d z j r y hy

end Langlands.Endoscopy.Cover
