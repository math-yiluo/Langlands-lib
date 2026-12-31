import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenPullback
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenTits
import Langlands.Endoscopy.Classical.TitsEvenRangeProof
import Langlands.Endoscopy.Classical.TitsEvenWingProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWingTransport
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPlaneProduct

/-! # Pinned pullback between completed split orthogonal flags -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.Shimura ClassicalTits ClassicalAdjoint
open ClassicalTits.Even.Chart (N G)
open EvenOrthogonal (Cuts StandardFlag)
open scoped Classical

/-- The action of inverse conjugation on a pure product of GL groups. -/
def PinnedBlocks.PullsBackProduct {F : Type} [RCLike F] {n : ℕ} {c d : Cuts n}
    {P Q : Type} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
    (B : BlockMap c d) (e : c.Blocks F ≃ₜ* P) (f : d.Blocks F ≃ₜ* Q) (γ : Q →ₜ* P) : Prop :=
  ∀ x, γ (f (B.act (1 : F ≃ₐ[F] F) (one_mul 1) x)) = e x

namespace WingPullback

variable {m : ℕ} {c d : Cuts m} {a : Signed (m+1)} {L M : Levi .even (m+1)}
  {F : Type} [RCLike F] {H J : Subgroup (G (m+1) F)} {P : Subgroup H} {Q : Subgroup J}

/-- Orientation of a completed chart relative to the first isotropic half. -/
def turn (m : ℕ) (t : Bool) : Signed (m+1) :=
  if t then swapLast (m+1) else Signed.identity (m+1)

def exchange (m : ℕ) (F : Type) [RCLike F] (t : Bool) : G (m+1) F :=
  if t then reflection m true F else 1

/-- A product chart together with the corresponding orientation of its dual level. -/
def IsChart (c : Cuts m) (L : Levi .even (m+1)) (t : Bool) (e : c.finish.Blocks F ≃ₜ* P) : Prop :=
  (wingLevel c).Relative L (turn m t) ∧
  ∀ x, (e x).val.val = exchange m F t * wingMatrix c x * (exchange m F t)⁻¹

private theorem turn_inverse (m : ℕ) (t : Bool) : (turn m t).inverse = turn m t := by
  cases t <;> rfl

private theorem exchange_inv (t : Bool) : (exchange m F t)⁻¹ = exchange m F t := by
  cases t
  · exact inv_one
  · exact reflection_inv m true F

private theorem right (a : Signed (m+1)) (t : Bool) :
    N F (a.comp (turn m t)) = N F a * exchange m F t := by
  cases t
  · change N F (a.comp (Signed.identity _)) = N F a * 1
    rw [Even.RootChange.comp_identity, mul_one]
  · apply Units.ext
    have hs : (exchange m F true).val = matrix .even F (swapLast (m+1)) :=
      Even.RootChange.swapMatrix_val
    rw [Units.val_mul, hs]
    change (Even.Chart.mono F (a.comp (swapLast _))).val =
      (Even.Chart.mono F a).val * matrix .even F (swapLast _)
    rw [Even.Chart.mono_val, Even.Chart.mono_val]
    exact (Even.RootChange.matrix_mul_swapLast F a).symm

private theorem left (a : Signed (m+1)) (t : Bool) :
    N F ((turn m t).comp a) = exchange m F t * N F a := by
  cases t
  · change N F ((Signed.identity _).comp a) = 1 * N F a
    rw [Even.RootChange.identity_comp, one_mul]
  · apply Units.ext
    have hs : (exchange m F true).val = matrix .even F (swapLast (m+1)) :=
      Even.RootChange.swapMatrix_val
    rw [Units.val_mul, hs]
    change (Even.Chart.mono F ((swapLast _).comp a)).val =
      matrix .even F (swapLast _) * (Even.Chart.mono F a).val
    rw [Even.Chart.mono_val, Even.Chart.mono_val]
    exact (Even.RootChange.swapLast_mul_matrix F a).symm

private theorem finish_flag (c : Cuts m) :
    ∃ p : StandardFlag m (1 : ℝˣ), Even.chartCuts p = c.finish := by
  refine ⟨⟨c,some ⟨1,by simp⟩⟩, ?_⟩
  simp [Even.chartCuts]

private theorem plain (c : Cuts m) :
    Even.Chart.plain (1 : ℝˣ) c.finish = wingLevel c := by
  simp [Even.Chart.plain, wingLevel]
  rfl

private theorem blocks (h : (wingLevel c).Relative (wingLevel d) a) :
    ∃ B : BlockMap c.finish d.finish, BC.Corresponds B a := by
  rw [← plain, ← plain] at h
  have h' : ∃! p : BlockMap c.finish d.finish × ZMod 2, Even.Corresponds p.1 p.2 a := by
    obtain ⟨p,hp⟩ := finish_flag c
    obtain ⟨q,hq⟩ := finish_flag d
    rw [← hp, ← hq] at h ⊢
    exact Even.Chart.exists_unique_block (s := p) (t := q) h
  obtain ⟨⟨B,z⟩,hz,-⟩ := h'
  change Even.Corresponds B z a at hz
  have he : z = 0 := by
    by_contra hn
    have ht := hz.2.1 hn
    rw [Cuts.last_finish] at ht
    exact (lt_irrefl _ ht)
  subst z
  exact ⟨B, Even.Chart.bc_of_corresponds hz⟩

private theorem identity_relative (h : L.pos = M.pos) (hg : L.galois = M.galois) :
    L.Relative M (turn m false) := by
  refine ⟨(fun he => by cases he), fun x => ?_, ?_⟩
  · simp only [turn, Bool.false_eq_true, ↓reduceIte, Signed.act_identity, hg]
  · exact (Finset.image_congr (g := id) (fun x _ => Signed.act_identity x)).trans
      (Finset.image_id.trans h)

section Examples

variable (c : Cuts m) [IsModuleTopology ℝ (evenMat m F)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m F)).IsPositive)

theorem special : IsChart c (wingLevel c) false (specialWingEquiv c hp) := by
  refine ⟨identity_relative rfl rfl, fun x => ?_⟩
  simp [specialWingEquiv_apply, exchange]

theorem full : IsChart c (wingLevel c) false (fullWingEquiv c hp) := by
  refine ⟨identity_relative rfl rfl, fun x => ?_⟩
  simp [fullWingEquiv_apply, exchange]

theorem otherSpecial : IsChart c (otherWingLevel c) true (otherSpecialEquiv c hp) :=
  ⟨(wingLevel_relative c).1, otherSpecialEquiv_apply c hp⟩

theorem otherFull : IsChart c (otherWingLevel c) true (otherFullEquiv c hp) :=
  ⟨(wingLevel_relative c).1, otherFullEquiv_apply c hp⟩

theorem plane (hc : c.last = m) : IsChart c (evenLevel c true) false (planeProductEquiv c hp hc) := by
  refine ⟨identity_relative (Even.Chart.finish_pos (1 : ℝˣ) c hc).symm rfl, fun x => ?_⟩
  simp [planeProductEquiv_apply, exchange]

end Examples

variable {t u : Bool} {e : c.finish.Blocks F ≃ₜ* P} {f : d.finish.Blocks F ≃ₜ* Q}

private theorem exists_conj (B : BlockMap c.finish d.finish) (g : G (m+1) F)
    (hg : ∀ x, g⁻¹ * (f (B.act (1 : F ≃ₐ[F] F) (one_mul 1) x)).val.val * g = (e x).val.val) :
    ∃ γ : Q →ₜ* P, (∀ q, (γ q).val.val = g⁻¹ * q.val.val * g) ∧
      PinnedBlocks.PullsBackProduct B e f γ := by
  have hh (q : Q) : ∃ p : P, p.val.val = g⁻¹ * q.val.val * g := by
    obtain ⟨y,rfl⟩ := f.surjective q
    obtain ⟨x,rfl⟩ := PinnedBlocks.act_surjective B (1 : F ≃ₐ[F] F) (one_mul 1) y
    exact ⟨_, (hg x).symm⟩
  choose v hv using hh
  let γ : Q →ₜ* P := {
    toFun := v
    map_one' := Subtype.ext (Subtype.ext (by
      change (v 1).val.val = (1 : G (m+1) F)
      rw [hv]
      change g⁻¹ * 1 * g = 1
      rw [mul_one, inv_mul_cancel]))
    map_mul' := fun x y => Subtype.ext (Subtype.ext (by
      change (v (x*y)).val.val = (v x).val.val * (v y).val.val
      rw [hv, hv, hv]
      change g⁻¹ * (x.val.val * y.val.val) * g = _
      group))
    continuous_toFun := by
      apply continuous_induced_rng.mpr
      apply continuous_induced_rng.mpr
      change Continuous (fun q => (v q).val.val)
      simp_rw [hv]
      exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
        continuous_const }
  refine ⟨γ, hv, fun x => Subtype.ext (Subtype.ext ?_)⟩
  exact (hv _).trans (hg x)

variable [IsModuleTopology ℝ (evenMat m F)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m F)).IsPositive)

/-- The pinned lift between any two of the completed charts, with either orientation. -/
theorem pullsBack (he : IsChart c L t e) (hf : IsChart d M u f) (ha : L.Relative M a) :
    ∃ B : BlockMap c.finish d.finish,
      BC.Corresponds B ((turn m u).comp (a.comp (turn m t))) ∧
      ∃ γ : Q →ₜ* P, (∀ q, (γ q).val.val = (EvenLift.splitLift F hp ha).rep.val⁻¹ *
        q.val.val * (EvenLift.splitLift F hp ha).rep.val) ∧
        PinnedBlocks.PullsBackProduct B e f γ := by
  have hb := (he.1.comp ha).comp (EvenLift.relative_inverse hf.1)
  rw [turn_inverse] at hb
  obtain ⟨B,hB⟩ := blocks hb
  refine ⟨B, hB, exists_conj B (N F a) ?_⟩
  intro x
  have hx := Even.ArchChart.gl_intertwine hp hB x
  rw [left, right] at hx
  let y := B.act (1 : F ≃ₐ[F] F) (one_mul 1) x
  have hxy : wingMatrix d y = exchange m F u * (N F a * exchange m F t) * wingMatrix c x *
      (exchange m F u * (N F a * exchange m F t))⁻¹ := (mul_inv_eq_iff_eq_mul.mpr hx).symm
  rw [← exchange_inv u] at hxy
  rw [hf.2, he.2, hxy]
  group

end WingPullback
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
