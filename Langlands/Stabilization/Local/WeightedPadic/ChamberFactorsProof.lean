import Langlands.Stabilization.Local.WeightedPadic.OneWallFactor

/-! # Assigning a single square denominator to each oriented wall -/

noncomputable section
open Classical Polynomial
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open Spectral GMFamily RationalChambers

universe v r

namespace ChamberScalar

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {P Q base : ↥(parabolics R a)} {v : a} {β : B}

private def pattern (R : Finset B) (a : Submodule ℝ B) (β : B) : Finset B :=
  R.filter (fun γ => ∀ T : ↥(parabolics R a), γ ∈ T.val ↔ β ∈ T.val)

private theorem membership (hβ : β ∈ R) {c : ℝ} (hc : 0 < c)
    (he : restrictedRoot a β = c • v) (T : ↥(parabolics R a)) {x : a}
    (ht : T.val = posSet R x) : β ∈ T.val ↔ 0 < ⟪v,x⟫ := by
  rw [ht,mem_posSet,and_iff_right hβ,← inner_restrictedRoot_subtype a β x,he,
    real_inner_smul_left,mul_pos_iff_of_pos_left hc]

private theorem pattern_eq (hv : IsAdjacentAlong R a P.val Q.val v) (h : β ∈ Q.val \ P.val) :
    pattern R a β = Q.val \ P.val := by
  obtain ⟨c,hc,he⟩ := changed (P := P) (Q := Q) hv h
  obtain ⟨hq,hp⟩ := Finset.mem_sdiff.mp h
  ext γ
  rw [pattern,Finset.mem_filter]
  constructor
  · rintro ⟨_,ht⟩
    exact Finset.mem_sdiff.mpr ⟨(ht Q).mpr hq,fun hg => hp ((ht P).mp hg)⟩
  · intro hg
    obtain ⟨d,hd,he'⟩ := changed (P := P) (Q := Q) hv hg
    have hr := root_mem Q (Finset.mem_sdiff.mp hg).1
    refine ⟨hr,fun T => ?_⟩
    obtain ⟨x,hx,ht⟩ := mem_parabolics_iff.mp T.prop
    exact (membership (x := ⟨x,hx.1⟩) hr hd he' T ht).trans
      (membership (x := ⟨x,hx.1⟩) (root_mem Q hq) hc he T ht).symm

private def representative (I : Finset B) : B := Classical.epsilon (fun β => β ∈ I)

private def keep (base : ↥(parabolics R a)) (d : B → ℂ[X]) (β : B) : ℂ[X] :=
  if β ∉ base.val ∧ representative (pattern R a β) = β then d β else 1

private theorem keep_base (d : B → ℂ[X]) (h : β ∈ base.val) : keep base d β = 1 := by
  simp [keep,h]

private theorem step (ht : Between base P Q) (hv : IsAdjacentAlong R a P.val Q.val v)
    (h : (Q.val \ P.val).Nonempty) (d : B → ℂ[X]) :
    ∃ β ∈ Q.val \ P.val, β ∉ base.val ∧ ∀ z : B → ℂ,
      (∏ γ ∈ Q.val, (keep base d γ).eval (z γ)) =
        (∏ γ ∈ P.val, (keep base d γ).eval (z γ)) * (d β).eval (z β) := by
  let β := representative (Q.val \ P.val)
  have hβ : β ∈ Q.val \ P.val := Classical.epsilon_spec h
  obtain ⟨hq,hp⟩ := Finset.mem_sdiff.mp hβ
  have hn : β ∉ base.val := fun hb => hp ((ht β (root_mem Q hq) (iff_of_true hb hq)).mp hb)
  refine ⟨β,hβ,hn,fun z => ?_⟩
  let f (γ : B) := (keep base d γ).eval (z γ)
  have hP : ∏ γ ∈ P.val \ Q.val, f γ = 1 := by
    apply Finset.prod_eq_one
    intro γ hγ
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hγ
    have hb : γ ∈ base.val := by
      by_contra hx
      exact hx ((ht γ (root_mem P h₁) (iff_of_false hx h₂)).mpr h₁)
    simp [f,keep_base d hb]
  have hQ : ∏ γ ∈ Q.val \ P.val, f γ = (d β).eval (z β) := by
    rw [Finset.prod_eq_single_of_mem β hβ]
    · have hx : representative (pattern R a β) = β := by rw [pattern_eq (P := P) (Q := Q) hv hβ]
      simp [f,keep,hn,hx]
    · intro γ hγ hne
      have hx : representative (pattern R a γ) ≠ γ := by
        rw [pattern_eq (P := P) (Q := Q) hv hγ]
        exact Ne.symm hne
      simp [f,keep,hx]
  change ∏ γ ∈ Q.val, f γ = (∏ γ ∈ P.val, f γ) * _
  rw [← Finset.prod_inter_mul_prod_sdiff Q.val P.val f,
    ← Finset.prod_inter_mul_prod_sdiff P.val Q.val f, hQ,hP,mul_one,Finset.inter_comm]

end ChamberScalar

open ChamberScalar in
/-- The last crossing adds just the chosen factor of its oriented wall. -/
theorem chamberFactors : ChamberFactorsStatement.{v,r} := by
  intro E _ _ Λ B _ _ _ R a hR ha base e hl S b ds hc hb hr
  choose g d hd using one_wall hR ha hl ds hb hr hc
  refine ⟨g,keep base d,fun β _ => ⟨(hd β).1,fun s hs => ?_⟩,fun Q => ?_⟩
  · unfold keep
    split
    · exact (hd β).2.1 s hs
    · simp
  induction hn : (Q.val \ base.val).card using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases he : base = Q
    · subst Q
      obtain ⟨c,hc0,hc'⟩ := hc
      apply TorusUnit.const hc0
      intro s hs
      rw [Finset.prod_eq_one (fun β hβ => by rw [keep_base d hβ,eval_one]),one_pow,one_mul,hc' s hs]
    obtain ⟨P,γ,ht,hv,hsub,hγ,hnot⟩ := last_crossing hR ha he
    have hlt : (P.val \ base.val).card < (Q.val \ base.val).card :=
      Finset.card_lt_card ⟨hsub,fun h => hnot (Finset.mem_sdiff.mp (h hγ)).1⟩
    have hu := ih _ (hlt.trans_eq hn) P rfl
    obtain ⟨β,hβ,hbβ,hstep⟩ := step ht hv.symm
      ⟨γ,Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hγ).1,hnot⟩⟩ d
    have hratio := (hd β).2.2 P Q _ hv.symm hβ hbβ
    refine (hu.mul hratio).congr (fun s hs => ?_)
    rw [hstep (fun γ => phase (g γ) s),mul_pow]
    have hne := nonzero hb P s hs
    field_simp

end Langlands.Stabilization.Local.WeightedPadic
