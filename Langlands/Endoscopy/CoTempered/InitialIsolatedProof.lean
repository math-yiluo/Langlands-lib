import Langlands.Endoscopy.CoTempered.InitialIsolated

/-! # Recovering the two isolated summands by character extension -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR Finsupp
open scoped Classical

universe w v a i l o
namespace InitialPairPacket

variable {W : Type w} {U : Type a} {S : DerivativeSystem.{w,v} W}
    {j : S.Rep ↪ U} {b : W} {F I : Module.End ℕ (U →₀ ℕ)} {t : S.Rep}
    (R : InitialPairPacket.{w,v,a,i,l,o} S j b I t)

private def restricts (x : R.P.Occ) : Prop :=
  ∀ p, R.P.pairing x (R.new.gen (.inl p)) = R.L.pairing R.src (R.old.gen p)

private theorem mult (x : R.P.Occ) : I (single (j t) 1) (R.P.label x) =
    if R.restricts x then 1 else 0 := by
  have he : (R.P.pullback R.q).pairing x = R.L.pairing R.src ↔ R.restricts x := by
    constructor
    · intro h p
      rw [← h,← R.keeps]
      rfl
    · intro h
      apply GoodFamily.addChar_ext
      intro p
      change R.P.pairing x (R.q (R.old.gen p)) = _
      rw [R.keeps,h]
  have h := R.branch.multiplicity R.injective R.simple R.src x
  rw [R.source,if_congr he rfl rfl] at h
  change (I (single (j t) 1) (R.P.label x) : ℂ) = _ at h
  split at h <;> simp_all

private theorem decompose :
    ∃ x y : R.P.Occ, I (single (j t) 1) = single (R.P.label x) 1 + single (R.P.label y) 1 ∧
      S.gen (R.occ x) b 1 = -S.gen (R.occ y) b 1 := by
  obtain ⟨signs,choose⟩ := GoodFamily.twoChoiceBranching R.old R.new R.compat R.fresh
    R.pair (by simp) R.P R.bijective (R.L.pairing R.src) false
  obtain ⟨x,⟨hx,hx'⟩,ux⟩ := choose 1 (.inl rfl)
  obtain ⟨y,⟨hy,hy'⟩,uy⟩ := choose (-1) (.inr rfl)
  have hne : R.P.label x ≠ R.P.label y := by
    intro h
    have he : x = y := R.simple h
    subst y
    rw [hx'] at hy'
    norm_num at hy'
  refine ⟨x,y,?_,by rw [R.value,R.value,hx',hy',neg_neg]⟩
  ext u
  by_cases h : u = R.P.label x
  · subst u
    rw [R.mult,ite_eq_left (show R.restricts x from hx),Finsupp.add_apply,single_eq_same,
      single_eq_of_ne hne,add_zero]
  by_cases h' : u = R.P.label y
  · subst u
    rw [R.mult,ite_eq_left (show R.restricts y from hy),Finsupp.add_apply,single_eq_same,
      single_eq_of_ne hne.symm,zero_add]
  rw [Finsupp.add_apply,single_eq_of_ne h,single_eq_of_ne h',add_zero]
  by_cases hs : u ∈ Set.range R.P.label
  · obtain ⟨z,rfl⟩ := hs
    rw [R.mult, ite_eq_right]
    intro hz
    rcases signs z hz with hp | hm
    · exact h (congrArg R.P.label (ux z ⟨hz,hp⟩))
    · exact h' (congrArg R.P.label (uy z ⟨hz,hm⟩))
  have hv := R.branch.outside R.injective R.src hs
  rw [R.source] at hv
  change (I (single (j t) 1) u : ℂ) = 0 at hv
  exact_mod_cast hv

private theorem lower (L : UnitaryLine S j F I (Multiset.replicate 2 (b,1)) 2)
    (hz : F (single (j t) 1) = 0) (x : R.P.Occ)
    (hx : single (j (R.occ x)) 1 ≤ I (single (j t) 1)) :
    single (j t) 1 ≤ F (single (j (R.occ x)) 1) := by
  obtain ⟨r,_,_,_,hr⟩ := L.step (R.param x)
  obtain ⟨v,hv⟩ := exists_add_of_le hx
  have hf := L.rule.commute (single (j t) 1)
  rw [hv,map_add,hz,map_zero,zero_add,smul_single,smul_eq_mul,mul_one] at hf
  have hu : single (j r) 1 ≤ single (j t) 2 :=
    hr.trans (by rw [← hf]; exact fun _ => Nat.le_add_right _ _)
  by_cases he : j r = j t
  · rwa [← he]
  have := single_le_iff.mp hu
  rw [single_eq_of_ne he] at this
  omega

end InitialPairPacket

theorem initialIsolated : InitialIsolatedStatement.{w,v,a,i,l,o} := by
  intro W U S j b F I t ht L R
  have hz : F (single (j t) 1) = 0 := L.reduced t fun h =>
    ht (Multiset.subset_of_le h (Multiset.mem_replicate.mpr ⟨by decide,rfl⟩))
  obtain ⟨x,y,he,hg⟩ := R.decompose
  rw [R.code,R.code] at he
  have hx := R.lower L hz x (by rw [he]; exact fun _ => Nat.le_add_right _ _)
  have hy := R.lower L hz y (by rw [he]; exact fun _ => Nat.le_add_left _ _)
  refine ⟨⟨_,_,he,hg,hx,hy⟩,?_⟩
  intro σ hσ
  obtain ⟨fx,fy⟩ := L.rule.split hz he hx hy
  by_cases h : j σ = j (R.occ x)
  · rwa [h]
  by_cases h' : j σ = j (R.occ y)
  · rwa [h']
  have := single_le_iff.mp hσ
  rw [he,Finsupp.add_apply,single_eq_of_ne h,single_eq_of_ne h'] at this
  omega

end Langlands.Endoscopy.CoTempered
