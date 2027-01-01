import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergLog
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLinearVolume

/-! # Recovering Heisenberg frames from signed matrix coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Module
open scoped Classical

universe u v

/-- Standard product coordinates on the short plane and long line. -/
def axes : Basis (Fin 2 ⊕ Unit) ℝ (ℂ × ℝ) :=
  Complex.orthonormalBasisOneI.toBasis.prod (OrthonormalBasis.singleton Unit ℝ).toBasis

private theorem axes_separate (x : ℂ × ℝ) (h : ∀ j, axes.coord j x = 0) : x = 0 := by
  apply axes.ext_elem_iff.mpr
  intro i
  rw [map_zero]
  exact h i

private theorem axes_signed : SignedEntries axes.coord axes := by
  intro j i hi
  change axes.repr (axes i) j ≠ 0 at hi
  rw [Basis.repr_self_apply] at hi
  have hij : i = j := by by_contra h; simp [h] at hi
  subst i
  refine ⟨?_, fun k hk => ?_⟩
  · change |axes.repr (axes j) j| = 1
    rw [Basis.repr_self_apply, ite_eq_left rfl, abs_one]
  · change axes.repr (axes k) j ≠ 0 at hk
    by_contra h
    rw [Basis.repr_self_apply, ite_eq_right h] at hk
    exact hk rfl

private theorem sign_basis {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (B : OrthonormalBasis I ℝ E) (s : I → ℝˣ)
    (hs : ∀ i, |(s i : ℝ)| = 1) :
    ∃ D : OrthonormalBasis I ℝ E, ∀ i, D i = (s i : ℝ) • B i := by
  let A := B.toBasis.unitsSMul s
  have h (i : I) : A i = (s i : ℝ) • B i := by
    unfold A
    rw [Basis.unitsSMul_apply]
    rfl
  have ho : Orthonormal ℝ A := by
    constructor
    · intro i
      rw [h, norm_smul, Real.norm_eq_abs, hs, B.orthonormal.1 i, one_mul]
    · intro i j hij
      rw [h, h, real_inner_smul_left, real_inner_smul_right, B.orthonormal.2 hij, mul_zero, mul_zero]
  exact ⟨A.toOrthonormalBasis ho, by rw [Basis.coe_toOrthonormalBasis]; exact h⟩

private theorem signs_prod (s : Fin 2 ⊕ Unit → ℝˣ) (hs : ∀ i, |(s i : ℝ)| = 1) :
    ∃ (p : OrthonormalBasis (Fin 2) ℝ ℂ) (a : OrthonormalBasis Unit ℝ ℝ),
      ∀ i, (p.toBasis.prod a.toBasis) i = (s i : ℝ) • axes i := by
  obtain ⟨p,hp⟩ := sign_basis Complex.orthonormalBasisOneI (fun i => s (.inl i)) (fun i => hs _)
  obtain ⟨a,ha⟩ := sign_basis (OrthonormalBasis.singleton Unit ℝ) (fun i => s (.inr i)) (fun i => hs _)
  refine ⟨p,a,?_⟩
  rintro (i|i) <;> ext <;> simp [axes, hp, ha]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {b : WeylLift S Q}

private theorem frame_of_signed {B : RootBases S} (e : (ℂ × ℝ) ≃ₗ[ℝ] w.reverseSpace)
    (h : SignedEntries axes.coord ((B.inversionBasis b w).map e.symm)) :
    ∃ c : Frame w, c.linear B b = e := by
  let D := (B.inversionBasis b w).map e.symm
  choose s hs hr using SignedEntries.match_basis axes_separate axes_signed h
  obtain ⟨p,a,ha⟩ := signs_prod s hs
  let A := p.toBasis.prod a.toBasis
  have hD (i) : A i ∈ Set.range D := (ha i).symm ▸ hr i
  choose r hr' using hD
  have hinj : Function.Injective r := fun i j hij => A.injective (by rw [← hr', ← hr', hij])
  have hcard := Fintype.card_congr (A.indexEquiv D)
  let o := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hinj,hcard⟩)
  let c : Frame w := ⟨p,a,o⟩
  refine ⟨c,LinearEquiv.toLinearMap_injective (A.ext fun i => ?_)⟩
  change A.equiv (B.inversionBasis b w) o (A i) = e (A i)
  rw [Basis.equiv_apply]
  exact e.symm_apply_eq.mp (hr' i)

/-- Each standard coordinate can be read in absolute value by a matrix entry. -/
def ReadsAxes {J : Type*} (d : J → Dual ℝ 𝔸) (f : (ℂ × ℝ) →ₗ[ℝ] 𝔸) : Prop :=
  ∀ i, ∃ j, ∀ x, |axes.coord i x| = |d j (f x)|

namespace ReadsAxes

variable {J : Type*} {d : J → Dual ℝ 𝔸} {f : (ℂ × ℝ) →ₗ[ℝ] 𝔸}

omit [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] in
theorem injective (h : ReadsAxes d f) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  apply axes_separate
  intro i
  obtain ⟨j,hj⟩ := h i
  exact abs_eq_zero.mp (by rw [hj,hx,map_zero,abs_zero])

/-- Identify the prescribed linear inclusion with a frame on the inversion space. -/
theorem frame (h : ReadsAxes d f) (A : EntryFrame S d) (hb : b.rep = 1)
    (hr : LinearMap.range f = w.reverseSpace) :
    ∃ c : Frame w, ∀ x, (c.linear A.bases b x : 𝔸) = f x := by
  let e := (LinearEquiv.ofInjective f h.injective).trans (LinearEquiv.ofEq _ _ hr)
  have he (x) : (e x : 𝔸) = f x := rfl
  have hm : b.MovesEntries d d := fun j => ⟨j,fun X => by rw [hb, R.ad_one]⟩
  have hs : SignedEntries axes.coord ((A.bases.inversionBasis b w).map e.symm) := by
    refine (A.inversion_entries b w hm).of_abs ?_
    intro i
    obtain ⟨j,hj⟩ := h i
    refine ⟨j,fun k => ?_⟩
    rw [Basis.map_apply, hj, ← he, LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨c,hc⟩ := frame_of_signed e hs
  exact ⟨c,fun x => by rw [hc]; exact he x⟩

end ReadsAxes

namespace Triple

open ClassicalForm.MatrixFrame
open scoped _root_.Matrix ComplexConjugate

variable {n : ℕ} (T : Triple n)

local notation "r₂" => ((Real.sqrt 2 / 2 : ℝ) : ℂ)

theorem upper_plane (x : ℂ × ℝ) : T.upper x T.i T.j = -r₂ * conj x.1 := by
  change T.corner.push (upperLog x) (T.slot 0) (T.slot 1) = _
  rw [T.push_entry]
  simp [coeff, upperLog]

theorem upper_line (x : ℂ × ℝ) :
    T.upper x T.i T.i.rev = -Complex.I * x.2 * T.coeff 2 := by
  change T.corner.push (upperLog x) (T.slot 0) (T.slot 2) = _
  rw [T.push_entry]
  simp [coeff, upperLog]

private theorem upper_weighted (x : ℂ × ℝ) :
    ((unitaryWeight T.i T.j : ℝ) : ℂ) * T.upper x T.i T.j = -conj x.1 := by
  rw [T.upper_plane, ← mul_assoc]
  have hs : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hw : (unitaryWeight T.i T.j : ℝ) = Real.sqrt 2 := by
    simp [unitaryWeight, T.fixed, T.ne]
  rw [hw, mul_neg, ← Complex.ofReal_mul, hs, Complex.ofReal_one, neg_mul, one_mul]

theorem reads_upper : ReadsAxes (read unitaryWeight) T.upper := by
  rintro (i|i)
  · fin_cases i
    · refine ⟨(T.i,T.j,false), fun x => ?_⟩
      have h := congrArg Complex.re (T.upper_weighted x)
      simp only [Complex.re_ofReal_mul, Complex.neg_re, Complex.conj_re] at h
      change |axes.repr x (.inl 0)| = |(unitaryWeight T.i T.j : ℝ) * (T.upper x T.i T.j).re|
      rw [h, abs_neg]
      rfl
    · refine ⟨(T.i,T.j,true), fun x => ?_⟩
      have h := congrArg Complex.im (T.upper_weighted x)
      simp only [Complex.im_ofReal_mul, Complex.neg_im, Complex.conj_im, neg_neg] at h
      change |axes.repr x (.inl 1)| = |(unitaryWeight T.i T.j : ℝ) * (T.upper x T.i T.j).im|
      rw [h]
      rfl
  · refine ⟨(T.i,T.i.rev,true), fun x => ?_⟩
    change |axes.repr x (.inr i)| =
      |(unitaryWeight T.i T.i.rev : ℝ) * (T.upper x T.i T.i.rev).im|
    rw [T.upper_line]
    have h : T.coeff 2 = 1 ∨ T.coeff 2 = -1 := by
      apply sq_eq_one_iff.mp
      rw [sq, T.coeff_sq]
    rcases h with h|h <;> simp [h, unitaryWeight, axes, Basis.prod_repr_inr]

theorem reads_lower : ReadsAxes (read unitaryWeight) T.lower := by
  intro i
  obtain ⟨⟨j,k,t⟩,h⟩ := T.reads_upper i
  refine ⟨(k,j,t),fun x => ?_⟩
  rw [h, read_eq, read_eq, unitaryWeight_symm k j, lower_apply]
  cases t <;> simp

variable {S P Q : ParabolicPair (ClassicalForm.unitaryReal n)}
  {a : WeylLift S P} {b : WeylLift S Q}
  {F : ClassicalTits.Frame .linear n ℂ (QuasiSplitUnitary.groupOf Complex.conjAe n)}
  {J : P.splitPart}

/-- For the weighted entry bases it suffices to identify the two inversion spaces. -/
theorem chart_of_ranges (A : EntryFrame S (read unitaryWeight))
    (ha : a.rep = 1) (hb : b.rep = 1) (hf : ∀ g, F.read g = g.val.val)
    (hJ : (J : Matrix (Fin n) (Fin n) ℂ) = ArchimedeanClassical.splitMatrix .linear ℂ
      (ClassicalTits.axis T.i - ClassicalTits.axis T.i.rev))
    (hc : LinearMap.range T.lower = (a.ratio b).reverseSpace)
    (hd : LinearMap.range T.upper = (a.ratio b).inverseLift.reverseSpace) :
    Nonempty (CoordinateChart F A.bases a b J T.i T.j) := by
  obtain ⟨c,lc⟩ := T.reads_lower.frame A hb hc
  obtain ⟨d,ld⟩ := T.reads_upper.frame A ha hd
  exact ⟨T.chart hf hJ c d lc ld⟩

end Triple
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
