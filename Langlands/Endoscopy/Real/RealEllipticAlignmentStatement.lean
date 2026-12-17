import Langlands.Endoscopy.Real.RealEllipticFrameStatement
import Langlands.Endoscopy.Real.RealEllipticTwistedInvariantStatement

/-! # Diagram-fixed representatives of real signed frames -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal hiding matrix
open EllipticPlanes EllipticFiltration EllipticKilling EllipticTriple EllipticPosition
  EllipticVector EllipticSpin EllipticWord EllipticSplitting EllipticToral EllipticCone
  EllipticDescent EllipticSingular EllipticExponential EllipticAxes EllipticCorner EllipticFrame
  EllipticKernel EllipticKostant EllipticBigCell

/-- Recover a real chart with the prescribed ambient reflection from a signed isometry. -/
def RealEllipticAlignmentStatement : Prop :=
  ∀ (m : ℕ) (d : ℝˣ) (s : PairSigns m) (r : ℂ) (Q : Mat m),
    r^2 = d.val → (star r = if Even m then -r else r) →
    EllipticFiltration.Isometry Q → Columns s Q → (∀ i j, Q (flip m i) (flip m j) = Q i j) →
    ∃ (e : Chart d s) (E : ComplexChart e), frame r E = Q ∧ E.mirror = epsilon m (complexUnit d)


namespace EllipticAlignment

universe u

variable {m : ℕ} {s : PairSigns m} {Q : Mat m}

theorem swap_real (j : Index m) : realIndex m (flip m j) = flip m (realIndex m j) := by
  unfold realIndex
  split <;> rfl

theorem twice_real (j : Index m) : realIndex m (realIndex m j) = j := by
  unfold realIndex
  split <;> simp

theorem flipped (hc : Columns s Q) : Columns s (fun i j => Q (flip m i) (flip m j)) := by
  intro j i
  cases i with
  | some i =>
    simpa [EllipticKernel.flip,Equiv.swap_apply_def] using
      (show Q (flip m j) (.inr (some i)) = (s (some i) : ℤ) *
        star (Q (flip m (realIndex m j)) (.inl (some i))) by rw [hc, swap_real])
  | none =>
    change Q (flip m j) (flip m (.inr none)) = (s none : ℤ) *
      star (Q (flip m (realIndex m j)) (flip m (.inl none)))
    rw [show flip m (.inr none) = .inl none by simp [EllipticKernel.flip],
      show flip m (.inl none) = .inr none by simp [EllipticKernel.flip], hc, swap_real, twice_real,
      star_mul, star_star]
    rcases Int.units_eq_one_or (s none) with hs|hs <;> simp [hs]

theorem norm_condition (hi : EllipticFiltration.Isometry Q) (hc : Columns s Q)
    {p : EllipticCohomology.Points m} (hp : Columns s (Q * Matrix.diagonal (torus p)))
    (i : Half m) : (p i)⁻¹ = star (p i) := by
  obtain ⟨j,hj⟩ : ∃ j, Q j (.inr i) ≠ 0 := by
    by_contra! hz
    simpa [hz] using hi (.inr i) (.inl i)
  have h := hp j i
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, star_mul, mul_comm (star _), ← mul_assoc, ← hc] at h
  apply Units.ext
  rw [Units.coe_star]
  exact mul_left_cancel₀ hj h

theorem preserve (hc : Columns s Q) {p : EllipticCohomology.Points m}
    (hp : ∀ i, (p i)⁻¹ = star (p i)) : Columns s (Q * Matrix.diagonal (torus p)) := by
  intro j i
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, hc, star_mul, mul_assoc, mul_comm (star _)]
  simp only [torus,hp,Units.coe_star]

theorem phase_of_square {x : ℂˣ} (h : (x ^ 2)⁻¹ = star (x ^ 2)) : x⁻¹ = star x := by
  have he : (x * star x) ^ 2 = 1 := by rw [mul_pow, ← star_pow, ← h, mul_inv_cancel]
  have hv : ((x : ℂ) * star (x : ℂ)) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_star, Units.val_one] using
      congrArg Units.val he
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_pow, Complex.ofReal_eq_one] at hv
  have h1 : Complex.normSq x.val = 1 := by nlinarith [Complex.normSq_nonneg x.val]
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul, Units.coe_star, Complex.star_def, Complex.mul_conj, h1]
  simp

variable [NeZero m] {G : Type u} [Group G] [MulAction G (algebra m)] {ρ : G →* Mat m}
  {ι : Point (X m) →* G} {φ : Wall m → SL →* G} {U V : Subgroup G}
  {S A : MulAut G} {τ B : algebra m → algebra m} {Y : algebra m} {k : Fin m → ℝ}

/-- Correct the diagonalizer keeping its real normalization on every plane. -/
theorem normalize (l : Lemmas.{u,0}) (R : Realization ρ U V matrix) (t : VectorTorus ρ ι)
    (a : Actions ρ matrix U V S A τ B) (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (hy : matrix Y = Matrix.diagonal (frequency k)) {h : G}
    (hf : B (h • Y) = h • Y) (hc : Columns s (ρ h)) :
    ∃ g : G, A g = g ∧ g • Y = h • Y ∧ Columns s (ρ g) := by
  have hr := regular R t l.spin l.toral hy (fun _ _ => grade_eq_of_frequency ha hp)
  obtain ⟨f,hf',he,_⟩ := fixed_diagonalizer l.vector l.kernel a R t hy hr h hf
  obtain ⟨v,hv⟩ := hr (h⁻¹ * f) (by rw [mul_smul, he, inv_smul_smul])
  have hfv : f = h * ι v := by rw [hv,mul_inv_cancel_left]
  let b : EllipticCohomology.Points m := fun i => i.elim 1 fun j => (project v (some j))⁻¹
  obtain ⟨w,hw⟩ := project_surjective l.spin b
  have hwf : w.comp (diagram m).toMonoidHom = w := by
    apply MonoidHom.ext
    exact (project_fixed w).mpr (by rw [hw]; rfl)
  let z := v * w
  have hz (i : Fin m) : project z (some i) = 1 := by
    simp [z,hw,b]
  let g := f * ι w
  have hg : A g = g := by rw [show g = f * ι w from rfl, map_mul, hf', diagram_action t a.diagram, hwf]
  have hgz : g = h * ι z := by rw [show g = f * ι w from rfl, hfv, mul_assoc, ← map_mul]
  have hv' : A h = h * ι (z * (z.comp (diagram m).toMonoidHom)⁻¹) := by
    rw [hgz, map_mul, diagram_action t a.diagram] at hg
    rw [map_mul, map_inv ι (z.comp (diagram m).toMonoidHom),
      ← mul_assoc, ← hg, mul_inv_cancel_right]
  have hc' : Columns s (ρ (A h)) := by
    rw [show ρ (A h) = fun i j => ρ h (flip m i) (flip m j) by ext; rw [a.diagram]]
    exact flipped hc
  rw [hv',map_mul,t.weights] at hc'
  have hn := norm_condition (t.isometry h) hc hc' none
  rw [map_mul,map_inv project (z.comp (diagram m).toMonoidHom),
    Pi.mul_apply, Pi.inv_apply, diagram_axis, ite_eq_left rfl, inv_inv, ← sq] at hn
  refine ⟨g,hg,?_,?_⟩
  · rw [hgz,mul_smul,R.diagonal_fixes hy (t.weights z)]
  · rw [hgz,map_mul,t.weights]
    apply preserve hc
    rintro (_|i)
    · exact phase_of_square hn
    · simp [hz]

variable {d : ℝˣ} {r : ℂ} {w : Fin m → ℝ} {D : Module.Dual ℂ (algebra m)}

/-- A diagram-fixed chart of the same signs, with a lift realizing a real translate of
    the given coadjoint functional and with trivial twisted splitting class. -/
def Aligned (ρ : G →* Mat m) (ι : Point (X m) →* G) (φ : Wall m → SL →* G)
    (S A : MulAut G) (d : ℝˣ) (s : PairSigns m) (r : ℂ) (w : Fin m → ℝ)
    (D : Module.Dual ℂ (algebra m)) : Prop :=
  ∃ (e : Chart d s) (E : ComplexChart e) (g q : G),
    E.mirror = epsilon m (complexUnit d) ∧ frame r E = ρ g ∧ A g = g ∧ S q = q ∧
    (∀ T, differential r E w T = D (q • T)) ∧
    ∃ (b : Word m (count m)) (u : Fin (count m) ≃ Upper m),
      (∀ j, act b j.castSucc (coroot (b j).val) = coroot (u j)) ∧
      remaining (act b (Fin.last _)) = ∅ ∧
      Trivial ι φ S A (-Complex.I • (cartan fun i => (extend (scaled w) i : ℂ))) g b

theorem of_meeting (align : RealEllipticAlignmentStatement)
    (kill : RealEllipticKillingStatement) (sing : RealEllipticSingularStatement)
    (l : Lemmas.{u,0}) (v : Data ρ ι φ U V matrix) (a : Actions ρ matrix U V S A τ B)
    {N : Subgroup G} (hn : N ≤ Subgroup.normalizer ι.range) (cover : OppositeCover U N V)
    (ha : StrictAnti w) (hp : ∀ i, 0 < w i) (hr : r ^ 2 = d.val)
    (hreal : star r = if Even m then -r else r) {h : G}
    (hd : Represents D h (cartan fun i => (extend (scaled w) i : ℂ))) (hc : Columns s (ρ h))
    {P : algebra m} (p : Principal P) (ho : Meets S D P) : Aligned ρ ι φ S A d s r w D := by
  let H := cartan fun i => (extend (scaled w) i : ℂ)
  let Y := -Complex.I • H
  have hr' : τ (h • Y) = h • Y := by
    have ht := v.lie.mul h Y
    rw [(cartan_dual kill w).initial kill] at ht
    exact v.lie.faithful (hc.rational (R := ρ h⁻¹) (by rw [← map_mul,mul_inv_cancel,map_one])
      ht.symm (a.realLie _))
  obtain ⟨q,Z,hq,he,sc⟩ := ho.sectionData kill sing v.lie a ha hp (cartan_dual kill w) hd hr' p
  have hc' : Columns s (ρ (q⁻¹ * h)) := by
    rw [map_mul]
    apply hc.mul
    intro i j
    rw [← a.real, map_inv, hq]
  have hz : (q⁻¹ * h) • Y = Z := by rw [mul_smul,he,inv_smul_smul]
  obtain ⟨g,hg,hg',hg''⟩ := normalize l v.lie v.torus a sc.decreasing sc.positive sc.initial
    (h := q⁻¹ * h) (by rw [hz,sc.fixed]) hc'
  have hgz : g • Y = Z := hg'.trans hz
  obtain ⟨e,E,hE,hm⟩ := align m d s r (ρ g) hr hreal (v.torus.isometry g) hg''
    (fun i j => by rw [← a.diagram,hg])
  refine ⟨e,E,g,q,hm,hE,hg,hq,?_,?_⟩
  · have heq : h • H = q • (g • H) := by
      apply smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero)
      dsimp only
      rw [← scalar v.lie, ← scalar v.lie, ← scalar v.lie, he, hgz]
    intro T
    rw [(represents kill v.lie hr hE.symm w).eq kill v.lie, hd.eq kill v.lie, heq,
      invariant kill v.lie]
  · obtain ⟨b,u,hb,hl⟩ := longest l.word m
    refine ⟨b,u,hb,hl,?_⟩
    exact EllipticVector.twisted l v a sc hn cover 1 g (map_one _) (by rw [one_smul]; exact hgz)
      (by rw [one_smul,sc.fixed]) b u hb hl

/-- The original chart can be replaced in the same real coadjoint orbit by one with
    the specified involution, with no diagram invariance imposed on the input. -/
theorem from_cone (orient : RealEllipticFrameStatement) (align : RealEllipticAlignmentStatement)
    (corner : RealEllipticCornerStatement) (kill : RealEllipticKillingStatement)
    (sing : RealEllipticSingularStatement) (tr : RealEllipticTripleStatement)
    (c : RealEllipticConeStatement) (ex : RealEllipticExponentialStatement)
    (l : Lemmas.{u,0}) (v : Data ρ ι φ U V matrix) (a : Actions ρ matrix U V S A τ B)
    (hs : Covers ρ) {N : Subgroup G} (hn : N ≤ Subgroup.normalizer ι.range)
    (cover : OppositeCover U N V) (ha : StrictAnti w) (hp : ∀ i, 0 < w i)
    (hr : r ^ 2 = d.val) (hreal : star r = if Even m then -r else r)
    {e : Chart d s} {E : ComplexChart e} (hl : InCone S (differential r E w)) :
    s = alternating m ∧ Aligned ρ ι φ S A d s r w (differential r E w) := by
  obtain ⟨f,F,he,hdet⟩ := orient m d s e E r hr
  obtain ⟨h,hh⟩ := hs _ (isometry hr F) hdet
  have hd := represents kill v.lie hr hh w
  rw [differential_same r he] at hd
  have hc : Columns s (ρ h) := hh.symm ▸ columns hreal F
  have hw := cartan_dual kill w
  let H := cartan fun i => (extend (scaled w) i : ℂ)
  have heq : differential r E w = killingForm ℂ (algebra m) (Complex.I • (h • (-Complex.I • H))) := by
    rw [← scalar v.lie, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact LinearMap.ext (hd.eq kill v.lie)
  have hr' : τ (h • (-Complex.I • H)) = h • (-Complex.I • H) := by
    have ht := v.lie.mul h (-Complex.I • H)
    rw [hw.initial kill] at ht
    exact v.lie.faithful (hc.rational (R := ρ h⁻¹) (by rw [← map_mul,mul_inv_cancel,map_one])
      ht.symm (a.realLie _))
  obtain ⟨P,p⟩ := tr m
  have ho := localCover c ex v.lie v.torus a hs p
  have hm := InCone.meets kill v.lie v.torus a p ho hr' heq hl
  exact ⟨of_meets corner kill v.lie v.torus a ha hp hw hd p hm hc,
    of_meeting align kill sing l v a hn cover ha hp hr hreal hd hc p hm⟩

end EllipticAlignment

end Langlands.Endoscopy.Real
