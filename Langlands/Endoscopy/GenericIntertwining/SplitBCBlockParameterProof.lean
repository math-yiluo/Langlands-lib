import Langlands.Endoscopy.GenericIntertwining.SplitBCBlockParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalResidualDiagonalProof
import Langlands.Endoscopy.GenericIntertwining.PadicSplitBlocksProof
import Langlands.Endoscopy.GenericIntertwining.PadicBaseFrameProof
import Langlands.Endoscopy.GenericIntertwining.PadicParameterRealizationProof
import Langlands.Endoscopy.Classical.TitsSplitBCGeometryProof
import Langlands.Endoscopy.Parameter.ParityMatrix

/-! # Constructing the parameter of a split classical Levi -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter ArtinBlocks
open _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open ArthurNormalization GLBlocks BC.Intervals
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints Classical

universe u uP uA v w i g r o a y z t

namespace SplitBCBlocks
open _root_.Matrix

variable {n m : ℕ} {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

private def Spectrum (A : ComplexGL m) : Prop :=
  A.val.det = 1 ∧ A.val.charpoly = A.inv.charpoly

private lemma charpoly_conj (S A : ComplexGL m) :
    (S * A * S⁻¹).val.charpoly = A.val.charpoly := by
  rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_inv, charpoly_units_conj]

private lemma spectrum_conj {A : ComplexGL m} (S : ComplexGL m) (h : Spectrum A) :
    Spectrum (S * A * S⁻¹) := by
  constructor
  · rw [Units.val_mul, Units.val_mul, det_units_conj, h.1]
  · change _ = ((S * A * S⁻¹)⁻¹).val.charpoly
    rw [show (S * A * S⁻¹)⁻¹ = S * A⁻¹ * S⁻¹ by group, charpoly_conj, charpoly_conj]
    exact h.2

private lemma spectrum_of_parity {Γ : Type u} [Group Γ] (ρ : Γ →* ComplexGL m) (ε : ℂ)
    (h : HasParity (.untwisted Γ) ρ ε ∧ GeneralLinearGroup.det.comp ρ = 1) (g : Γ) :
    Spectrum (ρ g) := by
  refine ⟨congrArg Units.val (DFunLike.congr_fun h.2 g), ?_⟩
  obtain ⟨_, B, hB, _⟩ := (parityMatrix Γ _ _ ρ ε).mp h.1
  have he : (ρ g).val.transpose * B.val * (ρ g).val = B.val := hB g
  have ht : (ρ g).val.transpose = (B * (ρ g)⁻¹ * B⁻¹).val := by
    rw [Units.val_mul, Units.val_mul]
    conv_rhs => lhs; lhs; rw [← he]
    rw [mul_assoc _ (ρ g).val, Units.mul_inv, mul_one, mul_assoc, Units.mul_inv, mul_one]
  rw [← charpoly_transpose, ht, charpoly_conj]
  rfl

private lemma spectrum_of_residual {W : Type u} [Group W] [TopologicalSpace W]
    (b : SplitBC.Family) (ψ : (b.index m : Classification.Index (Quadratic W)).Param)
    (φ : LRep .nonarchimedean (b.index m : Classification.Index (Quadratic W)).Weil
      (b.index m : Classification.Index (Quadratic W)).degree)
    (hφ : RepresentsTemperedParameter (b.index m) ψ φ)
    (w : (b.index m : Classification.Index (Quadratic W)).Weil) :
    Spectrum (φ.val (w,1)) := by
  obtain ⟨ρ,hρ,ht⟩ := ψ.property
  obtain ⟨τ,hτ,_,he⟩ := hφ
  obtain ⟨S,hS⟩ := Quotient.exact (hρ.trans hτ.symm)
  let x : ASource .nonarchimedean (b.index m : Classification.Index (Quadratic W)).Weil :=
    ((w,1),1)
  have hconj : S * ρ.val x * S⁻¹ = τ.val x := by rw [hS x, mul_inv_cancel_right]
  rw [← he]
  change Spectrum (τ.val x)
  rw [← hconj]
  apply spectrum_conj
  cases b with
  | sp => exact spectrum_of_parity ρ.val 1 ht x
  | oddSO => exact spectrum_of_parity ρ.val (-1) ht x

variable {b : SplitBC.Family} {c : Cuts n} {k : c.ends} {i : Fin n}

private lemma at_level (b : SplitBC.Family) (c : Cuts n) (i : Fin n) :
    restrict (BC.level b c) (axis i) (BC.level b c).level = (BC.level b c).level i := by
  have hm : (BC.level b c).level ∈ (BC.level b c).splitCenter := by
    refine ⟨?_, fun _ hr => (Finset.mem_filter.mp hr).2⟩
    ext j
    simp [BC.level, Signed.identity, Signed.act]
  change (if _ then dotProduct (axis i) _ else 0) = _
  simp [hm, axis]

private lemma axis_zero (b : SplitBC.Family) (c : Cuts n) (i : Fin n) :
    restrict (BC.level b c) (axis i) = 0 ↔ c.last ≤ i.val := by
  constructor
  · intro h
    rw [← zero_iff b, ← at_level, h]
    rfl
  intro hi
  have hc : CentralBlocks.coord (BC.level b c) i = 0 := by
    by_contra h
    obtain ⟨k,hk⟩ := inside_of_nonzero h
    exact hk.lt_last.not_ge hi
  funext x
  change (if x ∈ (BC.level b c).splitCenter then dotProduct (axis i) x else 0) = 0
  split
  · rename_i hx
    simp only [axis, single_dotProduct, one_mul]
    exact congrFun hc ⟨x,hx⟩
  · rfl

private lemma mem_lines {χ : Weight n} {a : Lattice n} :
    a ∈ standardLines (BC.level b c) χ ↔
      ((∃ i, axis i = a) ∨ (∃ i, -axis i = a) ∨ (BC.kind b = .symplectic ∧ a = 0)) ∧
        restrict (BC.level b c) a = χ := by
  unfold standardLines
  rw [Finset.mem_filter]
  split <;> simp_all [or_comm, or_left_comm]

private lemma negate {χ : Weight n} {a : Lattice n}
    (ha : a ∈ standardLines (BC.level b c) χ) :
    -a ∈ standardLines (BC.level b c) (-χ) := by
  obtain ⟨h,he⟩ := mem_lines.mp ha
  refine mem_lines.mpr ⟨?_, by rw [map_neg, he]⟩
  rcases h with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨hk,rfl⟩
  · exact .inr (.inl ⟨j,rfl⟩)
  · exact .inl ⟨j,(neg_neg _).symm⟩
  · exact .inr (.inr ⟨hk,neg_zero⟩)

private lemma axis_injective : Function.Injective (axis (n := n)) := by
  intro i j h
  by_contra hne
  have := congrFun h i
  simp [axis, Pi.single_eq_of_ne hne] at this

private lemma residual_size (b : SplitBC.Family) (c : Cuts n) {W : Type u} [Group W]
    [TopologicalSpace W] :
    (standardLines (BC.level b c) 0).card =
      (b.index (n - c.last) : Classification.Index (Quadratic W)).degree := by
  let s := BC.Intervals.span n c.last n
  let A := s.image axis
  let B := s.image (fun j => -axis j)
  have ha (a : Lattice n) : a ∈ A ↔ ∃ j : Fin n, c.last ≤ j.val ∧ axis j = a := by
    simp [A,s]
  have hb (a : Lattice n) : a ∈ B ↔ ∃ j : Fin n, c.last ≤ j.val ∧ -axis j = a := by
    simp [B,s]
  have he : standardLines (BC.level b c) 0 =
      if BC.kind b = .symplectic then insert 0 (A ∪ B) else A ∪ B := by
    ext a
    rw [mem_lines]
    constructor
    · rintro ⟨⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨hk,rfl⟩,h⟩
      · have hA := (ha _).mpr ⟨j,(axis_zero _ _ _).mp h,rfl⟩
        split <;> simp [hA]
      · rw [map_neg, neg_eq_zero] at h
        have hB := (hb _).mpr ⟨j,(axis_zero _ _ _).mp h,rfl⟩
        split <;> simp [hB]
      · simp [hk]
    · have hu (h : a ∈ A ∪ B) :
          ((∃ i, axis i = a) ∨ (∃ i, -axis i = a) ∨ (BC.kind b = .symplectic ∧ a = 0)) ∧
            restrict (BC.level b c) a = 0 := by
        rw [Finset.mem_union, ha, hb] at h
        rcases h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
        · exact ⟨.inl ⟨j,rfl⟩,(axis_zero _ _ _).mpr hj⟩
        · exact ⟨.inr (.inl ⟨j,rfl⟩), by rw [map_neg, (axis_zero _ _ _).mpr hj, neg_zero]⟩
      split
      · rename_i hk
        intro h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact ⟨.inr (.inr ⟨hk,rfl⟩), map_zero _⟩
        · exact hu h
      · exact hu
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    obtain ⟨j,_,rfl⟩ := (ha _).mp h₁
    obtain ⟨l,_,h⟩ := (hb _).mp h₂
    have := congrFun h j
    by_cases e : j = l <;> simp [axis,e] at this
  have hz : 0 ∉ A ∪ B := by
    rw [Finset.mem_union, ha, hb]
    rintro (⟨j,_,h⟩ | ⟨j,_,h⟩) <;> have := congrFun h j <;> simp [axis] at this
  have hc : (A ∪ B).card = 2 * (n - c.last) := by
    have hinj : Function.Injective (fun j : Fin n => -axis j) :=
      neg_injective.comp axis_injective
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective s axis_injective,
      Finset.card_image_of_injective s hinj, show s.card = _ from card_span c.last (le_refl n),
      two_mul]
  rw [he]
  cases b <;> simp [BC.kind, SplitBC.Family.index, Classification.Index.degree, hz, hc]

private lemma residual_torus (b : SplitBC.Family) (c : Cuts n)
    (A : ComplexGL (b.index (n - c.last) :
        Classification.Index (Quadratic (localWeilGroup F))).degree) (h : Spectrum A) :
    ∃ t₀ : Lattice n →+ Additive ℂˣ, ∀ t : Lattice n →+ Additive ℂˣ,
      (∀ j : Fin n, c.last ≤ j.val → t (axis j) = t₀ (axis j)) →
      IndexedDiagonal A
        (fun a : ↥(standardLines (BC.level b c) 0) => ((t a.val).toMul : ℂ)) := by
  obtain ⟨f,hz,hneg,hdiag⟩ := classicalResidualDiagonal A h.1 h.2
    (standardLines (BC.level b c) 0) (residual_size b c (W := localWeilGroup F))
    (fun a ha => by simpa only [neg_zero] using negate ha)
  refine ⟨fromAxes (fun j => Additive.ofMul (f (axis j))), ?_⟩
  intro t ht
  have he (j : Fin n) (hj : c.last ≤ j.val) : (t (axis j)).toMul = f (axis j) := by
    rw [ht j hj, fromAxes_axis]
    rfl
  have hval (a : ↥(standardLines (BC.level b c) 0)) : (t a.val).toMul = f a.val := by
    obtain ⟨a,ha⟩ := a
    change (t a).toMul = f a
    obtain ⟨ha,hr⟩ := mem_lines.mp ha
    rcases ha with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨_,rfl⟩
    · exact he j ((axis_zero b c j).mp hr)
    · rw [map_neg, neg_eq_zero] at hr
      rw [map_neg, hneg, toMul_neg, he j ((axis_zero b c j).mp hr)]
    · rw [map_zero, hz, toMul_zero]
  simpa only [hval] using hdiag

private lemma positive_equiv (b : SplitBC.Family) (hi : Inside c k i) :
    ∃ e : Fin (c.width k) ≃ ↥(standardLines (BC.level b c)
        (restrict (BC.level b c) (axis i))), ∀ j, (e j).val = axis (slot c k j) := by
  let f (j : Fin (c.width k)) : ↥(standardLines (BC.level b c)
      (restrict (BC.level b c) (axis i))) :=
    ⟨axis (slot c k j), mem_lines.mpr ⟨.inl ⟨_,rfl⟩,restrict_axis_eq b (slot_inside c k j) hi⟩⟩
  have hp : 0 < (BC.level b c).level i :=
    lt_of_le_of_ne (nonneg _ _ _) (Ne.symm (mt (zero_iff _ _ _).mp hi.lt_last.not_ge))
  have hbij : Function.Bijective f := by
    refine ⟨fun j l h => slot_injective c k (axis_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨a,ha⟩
    obtain ⟨ha,hr⟩ := mem_lines.mp ha
    have he := congrFun hr (BC.level b c).level
    rw [at_level] at he
    rcases ha with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨_,rfl⟩
    · rw [at_level] at he
      obtain ⟨l,hl⟩ := exists_slot ((hi.same_iff b j).mpr he)
      exact ⟨l,Subtype.ext (congrArg axis hl)⟩
    · rw [map_neg, Pi.neg_apply, at_level] at he
      have := nonneg b c j
      omega
    · rw [map_zero, Pi.zero_apply] at he
      omega
  exact ⟨Equiv.ofBijective f hbij,fun _ => rfl⟩

private def neg_equiv (b : SplitBC.Family) (c : Cuts n) (χ : Weight n) :
    ↥(standardLines (BC.level b c) χ) ≃ ↥(standardLines (BC.level b c) (-χ)) where
  toFun a := ⟨-a.val,negate a.property⟩
  invFun a := ⟨-a.val,by simpa only [neg_neg] using negate a.property⟩
  left_inv a := Subtype.ext (neg_neg _)
  right_inv a := Subtype.ext (neg_neg _)

private lemma diagonals (b : SplitBC.Family) (c : Cuts n)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
    (g : ClassicalReflection.Tower.base F) (t : Lattice n →+ Additive ℂˣ)
    (hop : OppositeBlocks (BC.level b c) X)
    (hzero : IndexedDiagonal ((X 0).2.val (g,1))
      (fun a : ↥(standardLines (BC.level b c) 0) => ((t a.val).toMul : ℂ)))
    (hgl : ∀ k : c.ends, ∃ (φ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
        (c.width k)) (C U : ComplexGL (c.width k)),
      (∀ i : Fin n, c.start k ≤ i.val → i.val < k.val →
        X (restrict (BC.level b c) (axis i)) = ⟨_, φ⟩) ∧
      φ.val (g,1) = C * U * C⁻¹ ∧ U.val.IsUpperTriangular ∧
      ∀ j, U.val j j = ((t (axis (slot c k j))).toMul : ℂ)) :
    StandardDiagonals (BC.level b c) X g t := by
  let D (χ : Weight n) := IndexedDiagonal ((X χ).2.val (g,1))
    (fun a : ↥(standardLines (BC.level b c) χ) => ((t a.val).toMul : ℂ))
  have both (i : Fin n) :
      D (restrict (BC.level b c) (axis i)) ∧ D (restrict (BC.level b c) (-axis i)) := by
    rw [map_neg]
    rcases lt_or_ge i.val c.last with hi | hi
    · obtain ⟨k,hk⟩ := locate c i hi
      obtain ⟨φ,C,U,hφ,he,hU,hd⟩ := hgl k
      obtain ⟨e,he'⟩ := positive_equiv b hk
      have hp : 0 < (BC.level b c).level i :=
        lt_of_le_of_ne (nonneg _ _ _) (Ne.symm (mt (zero_iff _ _ _).mp hi.not_ge))
      have ho := hop i hp
      dsimp only at ho
      rw [hφ i hk.1 hk.2] at ho
      obtain ⟨Z,hZ,hclass⟩ := ho
      unfold D
      rw [hφ i hk.1 hk.2,hZ]
      constructor
      · refine ⟨e,C,U,he,hU,fun j => ?_⟩
        simp only [he',hd]
      · obtain ⟨f,B,V,hB,hV,hf⟩ :=
          (classicalBlockDiagonals (g,1) φ C U he hU).1 Z hclass
        refine ⟨(f.trans e).trans (neg_equiv b c _),B,V,hB,hV,fun j => ?_⟩
        change V.val j j = ((t (-(e (f j)).val)).toMul : ℂ)
        simp only [hf,hd,he',map_neg,toMul_neg,Units.val_inv_eq_inv_val]
    · rw [(axis_zero b c i).mpr hi,neg_zero]
      exact ⟨hzero,hzero⟩
  intro χ hχ
  change D χ
  simp only [standardWeights, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hχ
  rcases hχ with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact hzero
  · exact (both i).1
  · exact (both i).2

end SplitBCBlocks

open SplitBCBlocks in
theorem splitBCBlockParameter : SplitBCBlockParameterStatement.{u,uP,uA,v,w,i,g,r,o,a,y,z,t} := by
  intro p hp F b n c cGL hGL L ψ e X V vA vM vN π W wA wM τ U uA uM σ h hir
    P hP pair hpair hcont χ C
  have hop : OppositeBlocks (BC.level b c) X := by
    intro i hi
    have hil : i.val < c.last := by
      by_contra! hr
      rw [residual b c i hr] at hi
      exact lt_irrefl _ hi
    obtain ⟨k,hk⟩ := locate c i hil
    obtain ⟨φ,Z,hφ,hZ,_,hd,_⟩ := h.2.1 k i hk.1 hk.2
    rw [map_neg] at hZ
    dsimp only
    rw [hφ]
    exact ⟨Z,hZ,hd⟩
  obtain ⟨φ₀,h₀,φ,hφ,he⟩ := h.2.2.1
  have hg : ∃ g : (b.index (n - c.last) : Classification.Index
      (Quadratic (localWeilGroup F))).Weil,
      CoTempered.ground (b.index (n - c.last)) g = (C.w⁻¹).val := by
    cases b <;> exact ⟨(C.w⁻¹).val,rfl⟩
  obtain ⟨g,hg⟩ := hg
  have hs := spectrum_of_residual b ψ φ hφ g
  rw [he,hg] at hs
  obtain ⟨t₀,ht₀⟩ := residual_torus (F := F) b c _ hs
  have hw := (padicArtinWeights.{u,t,0} F C.e).1 C.w C.neg
  obtain ⟨T,hr,hT,hocc⟩ := splitBCTorus F b c cGL hGL L ψ e X π τ σ h
    (baseReciprocityCandidate F C.e) (C.w⁻¹).val hw t₀
  have hdiag : StandardDiagonals (BC.level b c) X C.w⁻¹ T :=
    diagonals b c X C.w⁻¹ T hop (by rw [h₀]; exact ht₀ T hr) hT
  have hframe := BC.realizes F b c
  obtain ⟨J,hJ,hJp,hJt⟩ := padicSplitBlocks F C.e χ C.w C.neg (BC.level b c)
    (by cases b <;> decide) hframe.2.1 (by intro α; ext; simp [BC.level,Signed.identity,Signed.act])
    P hP X pair hpair hcont hop T hdiag
  refine ⟨J,hJ,hJp,?_,?_⟩
  · rw [hJt]
    exact hocc
  · let := PadicClassical.baseAlgebra F F.Carrier
    intro h'
    obtain ⟨_,_,_,hiff,_⟩ := padicBaseFrame.{u,uP,uA,u,u,y} F hframe
    rw [hJt]
    exact ((hiff T π).mpr hocc).central h' hir

end Langlands.Endoscopy.GenericIntertwining
