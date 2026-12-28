import Langlands.Endoscopy.GenericIntertwining.EvenChartParameter
import Langlands.Endoscopy.GenericIntertwining.EvenBlockGeometryProof
import Langlands.Endoscopy.GenericIntertwining.EvenResidualTorusProof
import Langlands.Endoscopy.GenericIntertwining.PadicSplitBlocksProof
import Langlands.Endoscopy.GenericIntertwining.PadicEvenBlocksProof

/-! # Combining the standard blocks of an even orthogonal flag -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter ArtinBlocks GLBlocks
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (wingAxis cells evenIndex)
open _root_.Langlands.Endoscopy.Classification
open ArthurNormalization LiftScalar Even BC.Intervals
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open scoped Langlands.PadicField.CanonicalLocalField Classical

universe u v q

namespace EvenBlocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}
  {s : StandardFlag m d} {K : Type q} [Field K] [Algebra F.Carrier K] {r : K}
  {X : Weight (m+1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n}
  {ψ : AdditiveCharacter F (baseExtension F)}
  {S : PadicClassical.Splitting F (baseExtension F) ψ}
  {z : AlgebraicClosure F.Carrier}

private lemma opposite (h : ChartData F s r X) (hL : (level s r).Standard) :
    OppositeBlocks (level s r) X := by
  intro i hi
  have hpos : i.val < (chartCuts s).last := by
    by_contra! he
    have hc := (axis_zero s r i).1.mpr he
    have hm : (level s r).level ∈ (level s r).splitCenter :=
      ⟨hL.2.2,fun _ hr => (Finset.mem_filter.mp hr).2⟩
    exact hi.ne' (congrFun hc ⟨_,hm⟩)
  have hw : wingAxis s r i = axis i := by
    refine ite_eq_right ?_
    intro ht
    have hn := Geometry.raw_nonneg (cells s) i
    simp only [Geometry.raw] at hn
    simp only [level,ite_eq_left ht,one_mul] at hi
    omega
  obtain ⟨k,hk⟩ := locate _ _ hpos
  obtain ⟨φ,Z,hφ,hZ,hd⟩ := h.1 k i hk.1 hk.2
  rw [hw] at hφ hZ
  rw [map_neg] at hZ
  dsimp only
  rw [hφ]
  exact ⟨Z,hZ,hd⟩

private lemma last_zero (s : StandardFlag m d) (r : K) (hs : S.ForDiscriminant d z)
    (hne : S ≠ .split) : restrict (level s r) (axis (Fin.last m)) = 0 :=
  (axis_zero s r _).2.mpr (Chart.nonsquare_last s (mt hs.1 hne))

private lemma empty_diagonal {n : ℕ} {ι : Type} [Fintype ι] (hι : Fintype.card ι = 0)
    (hn : n = 0) (A : ComplexGL n) (δ : ι → ℂ) : IndexedDiagonal A δ := by
  obtain ⟨B,U,hB,hU⟩ := triangular_form A
  refine ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin,hn,hι]),B,U,hB,hU,fun i => ?_⟩
  have := i.isLt
  omega

private def Diag (s : StandardFlag m d) (r : K)
    (X : Weight (m+1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    (S : PadicClassical.Splitting F (baseExtension F) ψ) (w : ClassicalReflection.Tower.base F)
    (t : ClassicalTits.Lattice (m+1) →+ Additive ℂˣ) (χ : Weight (m+1)) : Prop :=
  IndexedDiagonal ((X χ).2.val (w,1)) (fun a : ↥(standardLines (level s r) χ) =>
    ((t a.val).toMul : ℂ) * (SignedOrbit.character S.sign (decide (0 < a.val (Fin.last m))) w : ℂ))

private lemma zero_diagonal (h : ChartData F s r X) (hz : z ^ 2 = algebraMap F.Carrier _ d.val)
    (hs : S.ForDiscriminant d z) (w : ClassicalReflection.Tower.base F) :
    ∃ t₀ : ClassicalTits.Lattice (m+1) →+ Additive ℂˣ,
    ∀ t : ClassicalTits.Lattice (m+1) →+ Additive ℂˣ,
      (∀ i : Fin (m+1), (chartCuts s).last ≤ i.val → t (axis i) = t₀ (axis i)) →
      Diag s r X S w t 0 := by
  have hc := (evenBlockGeometry s r).2.1
  rcases h.2 with ⟨hl,hx⟩ | ⟨k,η,hk,hη,π,φ₀,φ,hx,hφ,he⟩
  · refine ⟨0,fun t _ => empty_diagonal ?_ hx _ _⟩
    rw [Fintype.card_coe,hc,hl,Nat.sub_self,mul_zero]
  have heq : (standardLines (level s r) 0).card = (evenIndex k η).degree := by
    rw [hc]
    change _ = 2 * (k+1)
    omega
  obtain ⟨t₀,ht₀⟩ := evenResidualTorus F d z hz ψ S hs η hη (level s r) (Fin.last m)
    (last_zero s r hs) heq π φ₀ φ hφ he w
  refine ⟨t₀,fun t ht => ?_⟩
  unfold Diag
  rw [hx]
  exact ht₀ t fun i hi => ht i ((axis_zero s r i).2.mp hi)

private lemma diagonal_of_ne (hs : S.ForDiscriminant d z) {χ : Weight (m+1)} (hχ : χ ≠ 0)
    {w : ClassicalReflection.Tower.base F} {t : ClassicalTits.Lattice (m+1) →+ Additive ℂˣ}
    (h : IndexedDiagonal ((X χ).2.val (w,1))
      (fun a : ↥(standardLines (level s r) χ) => ((t a.val).toMul : ℂ))) : Diag s r X S w t χ := by
  have he (a : ↥(standardLines (level s r) χ)) :
      (SignedOrbit.character S.sign (decide (0 < a.val (Fin.last m))) w : ℂ) = 1 := by
    by_cases hp : 0 < a.val (Fin.last m)
    · have ha := (positive_iff a.property _).mp hp
      have hr := (mem_lines.mp a.property).2
      rw [ha] at hr
      have hsp : S = .split := by
        by_contra hn
        exact hχ (hr.symm.trans (last_zero s r hs hn))
      rw [hsp,decide_eq_true hp]
      rfl
    · rw [decide_eq_false hp]
      rfl
  unfold Diag
  simpa only [he,mul_one] using h

private def neg_equiv {n : ℕ} (L : Levi .even n) (χ : Weight n) :
    ↥(standardLines L χ) ≃ ↥(standardLines L (-χ)) where
  toFun a := ⟨-a.val,negate a.property⟩
  invFun a := ⟨-a.val,by simpa only [neg_neg] using negate a.property⟩
  left_inv a := Subtype.ext (neg_neg _)
  right_inv a := Subtype.ext (neg_neg _)

private def Forms (s : StandardFlag m d) (r : K)
    (X : Weight (m+1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    (w : ClassicalReflection.Tower.base F) (t : ClassicalTits.Lattice (m+1) →+ Additive ℂˣ) : Prop :=
  let c := chartCuts s
  ∀ k : c.ends, ∃ (φ Z : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (c.width k))
    (B U : ComplexGL (c.width k)),
    (∀ i, Inside c k i → X (restrict (level s r) (wingAxis s r i)) = ⟨_,φ⟩ ∧
      X (restrict (level s r) (-wingAxis s r i)) = ⟨_,Z⟩) ∧ lClassOf Z = lClassOf (dualL φ) ∧
    φ.val (w,1) = B * U * B⁻¹ ∧ U.val.IsUpperTriangular ∧
    ∀ j, U.val j j = ((t (wingAxis s r (slot c k j))).toMul : ℂ)

private lemma forms_exist (h : ChartData F s r X) (w : ClassicalReflection.Tower.base F)
    (t₀ : ClassicalTits.Lattice (m+1) →+ Additive ℂˣ) :
    ∃ t : ClassicalTits.Lattice (m+1) →+ Additive ℂˣ,
      (∀ i : Fin (m+1), (chartCuts s).last ≤ i.val → t (axis i) = t₀ (axis i)) ∧
      Forms s r X w t := by
  let c := chartCuts s
  choose φ Z hφ hZ hd using fun k : c.ends => h.1 k _ (first_mem c k).1 (first_mem c k).2
  obtain ⟨u,hu,ht⟩ := torus_of_blocks c (fun k => (φ k).val (w,1)) (t₀.comp (turn s r).act)
  refine ⟨u.comp (turn s r).act,?_,fun k => ?_⟩
  · intro i hi
    rw [AddMonoidHom.comp_apply,turn_axis]
    by_cases e : i.val = m ∧ Turned s r
    · rw [show wingAxis s r i = -axis i from ite_eq_left e,map_neg,hu i hi,
        AddMonoidHom.comp_apply,turn_axis,show wingAxis s r i = -axis i from ite_eq_left e,
        map_neg,neg_neg]
    · rw [show wingAxis s r i = axis i from ite_eq_right e,hu i hi,AddMonoidHom.comp_apply,
        turn_axis,show wingAxis s r i = axis i from ite_eq_right e]
  · obtain ⟨B,U,hB,hU,hdiag⟩ := ht k
    refine ⟨φ k,Z k,B,U,?_,hd k,hB,hU,fun j => ?_⟩
    · intro i hi
      have he := (oriented_eq r (first_mem c k) i).1.mpr hi
      refine ⟨by rw [he]; exact hφ k,?_⟩
      rw [map_neg,he,← map_neg]
      exact hZ k
    · rw [AddMonoidHom.comp_apply,← turn_axis,turn_twice]
      exact hdiag j

variable {w : ClassicalReflection.Tower.base F} {t : ClassicalTits.Lattice (m+1) →+ Additive ℂˣ}

private lemma forms_diag (hs : S.ForDiscriminant d z) (h : Forms s r X w t)
    (hz : Diag s r X S w t 0) : EvenDiagonals (level s r) (Fin.last m) X S.sign w t := by
  let L := level s r
  let D := Diag s r X S w t
  have both (i : Fin (m+1)) :
      D (restrict L (wingAxis s r i)) ∧ D (restrict L (-wingAxis s r i)) := by
    have hzero : restrict L (wingAxis s r i) = 0 ↔ (chartCuts s).last ≤ i.val := by
      unfold wingAxis
      split <;> simpa [L] using (axis_zero s r i).2
    rcases lt_or_ge i.val (chartCuts s).last with hi | hi
    · obtain ⟨k,hk⟩ := locate _ _ hi
      obtain ⟨φ,Z,B,U,hφ,hd,he,hU,hdiag⟩ := h k
      obtain ⟨e,he'⟩ := ((evenBlockGeometry s r).2.2 k i hk.1 hk.2).1
      have hn := mt hzero.mp hi.not_ge
      constructor
      · apply diagonal_of_ne hs hn
        rw [(hφ i hk).1]
        refine ⟨e,B,U,he,hU,fun j => ?_⟩
        simp only [he',hdiag]
      · apply diagonal_of_ne hs (by rw [map_neg]; exact neg_ne_zero.mpr hn)
        rw [(hφ i hk).2,map_neg]
        obtain ⟨f,C,V,hC,hV,hf⟩ := (classicalBlockDiagonals (w,1) φ B U he hU).1 Z hd
        refine ⟨(f.trans e).trans (neg_equiv L _),C,V,hC,hV,fun j => ?_⟩
        change V.val j j = ((t (-(e (f j)).val)).toMul : ℂ)
        simp only [hf,hdiag,he',map_neg,toMul_neg,Units.val_inv_eq_inv_val]
    · rw [map_neg,hzero.mpr hi,neg_zero]
      exact ⟨hz,hz⟩
  have axes (i : Fin (m+1)) : D (restrict L (axis i)) ∧ D (restrict L (-axis i)) := by
    have hi := both i
    unfold wingAxis at hi
    split at hi
    · rw [neg_neg] at hi
      exact hi.symm
    · exact hi
  intro χ hχ
  change D χ
  simp only [standardWeights, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hχ
  rcases hχ with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact hz
  · exact (axes i).1
  · exact (axes i).2

private lemma forms_coordinates (h : Forms s r X w t) (k : (chartCuts s).ends)
    (i : Fin (m+1)) (hi : Inside (chartCuts s) k i) :
    Coordinates t (∑ j, wingAxis s r (slot (chartCuts s) k j))
      ((X (restrict (level s r) (wingAxis s r i))).2.val (w,1)) := by
  obtain ⟨φ,_,B,U,hφ,_,he,hU,hd⟩ := h k
  rw [(hφ i hi).1]
  change Coordinates t _ (φ.val _)
  rw [he]
  exact .conj B (.upper U (fun j => wingAxis s r (slot (chartCuts s) k j)) hU hd)

end EvenBlocks

open EvenBlocks in
theorem evenChartParameter : EvenChartParameterStatement.{u,v,q} := by
  intro p hp F m d s K hK hA r b L c hL P hP X hX pair hpair hcont ψ C z hz S hs
  obtain ⟨t₀,ht₀⟩ := zero_diagonal hX hz hs C.w⁻¹
  obtain ⟨T,hr,hT⟩ := forms_exist hX C.w⁻¹ t₀
  have hop : OppositeBlocks L X := opposite hX hL
  have hd : EvenDiagonals L (Fin.last m) X S.sign C.w⁻¹ T := forms_diag hs hT (ht₀ T hr)
  have hJ : ∃ J : PadicClassical.Parameter.{u,v} ψ C.w L P,
      J.splitting = S ∧ J.pair = pair ∧ J.torus = T := by
    by_cases hsq : IsSquare d.val
    · have he := hs.1 hsq
      rw [he] at hd ⊢
      have hg (α) : L.galois.act α = α := by simp [L,level,hsq,Signed.act_identity]
      refine padicSplitBlocks F C.e ψ C.w C.neg L (by decide) hL hg P hP X pair hpair hcont hop T ?_
      intro χ hχ
      obtain ⟨f,B,U,hB,hU,hf⟩ := hd χ hχ
      refine ⟨f,B,U,hB,hU,fun i => ?_⟩
      rw [hf]
      dsimp only
      cases decide (0 < (f i).val (Fin.last m)) <;> exact mul_one ((T (f i).val).toMul : ℂ)
    · have hn : S ≠ .split := by
        intro he
        obtain ⟨E,_,hE⟩ := hs.2 hsq
        rw [he] at hE
        exact hE
      refine padicEvenBlocks F C.e ψ C.w C.neg S hn L (Fin.last m) hL ?_
        P hP X pair hpair hcont hop T hd
      intro α i
      have hi : i.val = m ↔ i = Fin.last m := ⟨fun he => Fin.ext he,fun he => by rw [he]; rfl⟩
      simp [L,level,hsq,Signed.act,swapLast,hi]
  obtain ⟨J,hJS,hJp,hJt⟩ := hJ
  refine ⟨J,hJS,hJp,?_⟩
  rw [hJt]
  exact fun k i hi hj => forms_coordinates hT k i ⟨hi,hj⟩

end Langlands.Endoscopy.GenericIntertwining
