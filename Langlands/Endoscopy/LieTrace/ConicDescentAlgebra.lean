import Langlands.Endoscopy.LieTrace.ConicHoweProof
import Langlands.Endoscopy.LieTrace.ConicIsometry
import Langlands.Algebra.AdjointCentralizerNilpotentRemainder

/-! # Orthogonal splittings and restriction of the rational triple cone -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.ConicDescent
open Langlands.Algebra LieAlgebra Module ConicGerm

variable {F : Type} [Field F] [CharZero F] {Y : Type} [LieRing Y] [LieAlgebra F Y]
  [FiniteDimensional F Y] {β : LinearMap.BilinForm F Y}
  {P : Submodule F Y} {H : LieSubalgebra F Y}

omit [CharZero F] in
lemma orth_eq (hn : β.Nondegenerate) {Q : Submodule F Y} (hc : IsCompl P Q)
    (ho : ∀ x : P, ∀ y : Q, β y x = 0) : P = β.orthogonal Q := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy => ho ⟨x,hx⟩ ⟨y,hy⟩
  rw [LinearMap.BilinForm.finrank_orthogonal hn]
  have := Submodule.finrank_add_eq_of_isCompl hc
  omega

omit [CharZero F] in
lemma restricted (hs : β.IsSymm) (hn : β.Nondegenerate) {Q : Submodule F Y}
    (hc : IsCompl P Q) (ho : ∀ x : P, ∀ y : Q, β y x = 0) :
    (β.restrict Q).Nondegenerate := by
  rw [LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hs.isRefl,
    ← orth_eq hn hc ho]
  exact hc.symm

omit [CharZero F] [FiniteDimensional F Y] in
lemma lift_triple {h z w : H} (ht : IsSl2Triple h z w) :
    IsSl2Triple (h : Y) (z : Y) (w : Y) :=
  ⟨fun he => ht.h_ne_zero (Subtype.ext he), congrArg Subtype.val ht.lie_e_f,
    congrArg Subtype.val ht.lie_h_e_nsmul, congrArg Subtype.val ht.lie_h_f_nsmul⟩

lemma weight_stable {h z w : H} (ht : IsSl2Triple h z w) (t : Fˣ) (g : Y ≃ₗ⁅F⁆ Y)
    (hg : ∀ (y : Y) (m : ℤ), ⁅(h : Y),y⁆ = (m : F) • y → g y = ((t : F) ^ m) • y) :
    ∀ y : H, g y ∈ H := by
  intro y
  have hm : y ∈ ⨆ m : ℤ, (ad F H h).eigenspace (m : F) := by
    rw [LieKernel.CartanSaturation.triple_weight_span integralSl2Weights ht]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x : H => g x ∈ H) hm ?_ (by simp)
    (fun _ _ ha hb => by simpa using H.add_mem ha hb)
  intro m x hx
  have he : ⁅h,x⁆ = (m : F) • x := End.mem_eigenspace_iff.mp hx
  rw [hg x m (congrArg Subtype.val he)]
  exact H.smul_mem _ x.2

variable [HasCentralRadical F Y]

lemma cone_smul (a : Fˣ) (x : Y) (hx : x ∈ tripleCone Y) : a • x ∈ tripleCone Y := by
  obtain ⟨hd,hn⟩ := (ConicHowe.mem_tripleCone_iff F x).mp hx
  rw [Units.smul_def,ConicHowe.mem_tripleCone_iff F,map_smul]
  exact ⟨Submodule.smul_mem _ _ hd, hn.smul _⟩

lemma cone_killing [IsKilling F H] (y : H) (hy : (y : Y) ∈ tripleCone Y) : y ∈ tripleCone H := by
  have hn := ((ConicHowe.mem_tripleCone_iff F _).mp hy).2
  exact or_iff_not_imp_left.mpr fun hz =>
    jacobsonMorozov y hz (H.isNilpotent_ad_of_isNilpotent_ad (x := y) hn)

lemma cone_centralizer {s : Y} (hs : (ad F Y s).IsSemisimple)
    (y : adjointCentralizer (K := F) s) (hy : (y : Y) ∈ tripleCone Y) :
    y ∈ tripleCone (adjointCentralizer (K := F) s) := by
  have : IsKilling F (Y ⧸ center F Y) := isKilling_centerQuotient
    (HasCentralRadical.radical_eq_center (R := F) (L := Y))
  have := hasCentralRadical_adjointCentralizer hs
  obtain ⟨hd,hn⟩ := (ConicHowe.mem_tripleCone_iff F _).mp hy
  exact (ConicHowe.mem_tripleCone_iff F _).mpr
    ⟨mem_derived_adjointCentralizer_of_isNilpotent_ad hs y hd hn,
     LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad _ hn⟩

lemma jordan_nonzero [IsKilling F (Y ⧸ center F Y)] (hc : center F Y = ⊥)
    (x : Y) (hx : x ∉ tripleCone Y) : ad F Y (adjointJordanSemisimpleWithCenter (K := F) x) ≠ 0 := by
  intro h
  have hd := (isCompl_center_derived_of_radical_eq_center
    (HasCentralRadical.radical_eq_center (R := F) (L := Y))).sup_eq_top
  rw [hc, LieSubmodule.bot_toSubmodule, bot_sup_eq] at hd
  have hn := isNilpotent_ad_sub_adjointJordanSemisimpleWithCenter (K := F) x
  rw [map_sub,h,sub_zero] at hn
  exact hx ((ConicHowe.mem_tripleCone_iff F _).mpr ⟨by simpa using (show x ∈ (derivedSeries F Y 1).toSubmodule by rw [hd]; trivial),hn⟩)

omit [CharZero F] [FiniteDimensional F Y] [HasCentralRadical F Y] in
lemma center_orth (hi : β.lieInvariant Y) (p : center F Y) (y : derivedSeries F Y 1) :
    β y p = 0 := by
  have hy : (y : Y) ∈ (derivedSeries F Y 1 : Submodule F Y) := y.2
  rw [coe_derivedSeries_one_eq] at hy
  refine Submodule.span_induction (p := fun x _ => β x p = 0) ?_ (by simp)
    (fun x y _ _ hx hy => by simp [hx,hy]) (fun c x _ hx => by simp [hx]) hy
  rintro _ ⟨a,b,rfl⟩
  rw [hi, show ⁅a, (p : Y)⁆ = 0 from p.2 a, map_zero, neg_zero]

end Langlands.Endoscopy.LieTrace.ConicDescent
