import Langlands.Endoscopy.Real.RealEllipticTripleStatement

/-! # The singular Kostant section and the twisted splitting factor -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticFiltration EllipticKilling EllipticTriple EllipticPosition EllipticVector
  EllipticSpin EllipticWord EllipticBigCell EllipticKostant EllipticSplitting

attribute [local instance 100] LieRing.ofAssociativeRing

/-- At vanishing vector determinant, the Kostant section lies in the diagram-fixed algebra. -/
def RealEllipticSingularStatement : Prop :=
  ∀ (m : ℕ) [NeZero m] (E Z : algebra m), Principal E → Slice E Z → (matrix Z).det = 0 →
    ∀ i j, matrix Z (EllipticKernel.flip m i) (EllipticKernel.flip m j) = matrix Z i j


namespace EllipticSingular

universe u

variable {m : ℕ} {G : Type u} [Group G] [MulAction G (algebra m)]
  {ρ : G →* Mat m} {U V : Subgroup G} {S A : MulAut G} {τ F : algebra m → algebra m}
  {E H Z : algebra m} {w : Fin m → ℝ}
  {D : Module.Dual ℂ (algebra m)}

theorem invariant (k : RealEllipticKillingStatement) (r : Realization ρ U V matrix)
    (g : G) (X Y : algebra m) :
    killingForm ℂ (algebra m) (g • X) (g • Y) = killingForm ℂ (algebra m) X Y := by
  rw [k, k, r.equivariant, r.equivariant,
    show ρ g * matrix X * ρ g⁻¹ * (ρ g * matrix Y * ρ g⁻¹) =
      ρ g * (matrix X * matrix Y) * ρ g⁻¹ by
        rw [← mul_assoc, ← mul_assoc, mul_assoc (ρ g * matrix X), ← map_mul, inv_mul_cancel,
          map_one, mul_one, mul_assoc (ρ g)], Matrix.trace_mul_comm, ← mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, one_mul]

theorem scalar (r : Realization ρ U V matrix) (g : G) (c : ℂ) (X : algebra m) :
    g • (c • X) = c • (g • X) := by
  have he (Y : algebra m) : matrix (c • Y) = c • matrix Y := map_smul LinearMap.toMatrix' _ Y.val
  apply r.faithful
  rw [r.equivariant, he, he, r.equivariant, Matrix.mul_smul, Matrix.smul_mul]

/-- The functional has toral representative `H` for the embedding induced by `h`. -/
def Represents (D : Module.Dual ℂ (algebra m)) (h : G) (H : algebra m) : Prop :=
  ∀ T, D (h • T) = killingForm ℂ (algebra m) H T

/-- The real coadjoint orbit meets the section through the imaginary Whittaker dual. -/
def Meets (S : MulAut G) (D : Module.Dual ℂ (algebra m)) (E : algebra m) : Prop :=
  ∃ (q : G) (Z : algebra m), S q = q ∧ Slice E Z ∧ Represents D q (Complex.I • Z)

theorem Represents.eq (k : RealEllipticKillingStatement) (r : Realization ρ U V matrix)
    {h : G} (hd : Represents D h H) (T : algebra m) :
    D T = killingForm ℂ (algebra m) (h • H) T := by
  simpa only [smul_inv_smul] using (hd (h⁻¹ • T)).trans (invariant k r h H (h⁻¹ • T)).symm

variable [NeZero m]

theorem nondegenerate (k : RealEllipticKillingStatement) {X Y : algebra m}
    (he : ∀ T, killingForm ℂ (algebra m) X T = killingForm ℂ (algebra m) Y T) : X = Y := by
  have h (W : algebra m) (i j : EvenOrthogonal.Index m) :
      killingForm ℂ (algebra m) W (paired j i) = 4 * (m : ℂ) * matrix W i j := by
    rw [← unit_pairing k j i W, k, k, Matrix.trace_mul_comm]
  apply matrix_injective
  ext i j
  apply mul_left_cancel₀ (four_ne (m := m))
  rw [← h, ← h, he]

theorem Represents.translate (k : RealEllipticKillingStatement) (r : Realization ρ U V matrix)
    {h q : G} (hd : Represents D h H) (hz : Represents D q (Complex.I • Z)) :
    h • (-Complex.I • H) = q • Z := by
  have he : h • H = q • (Complex.I • Z) :=
    nondegenerate k fun T => (hd.eq k r T).symm.trans (hz.eq k r T)
  rw [scalar r, he, scalar r, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem singular (r : Realization ρ U V matrix) {g : G} (hc : CartanDual w H)
    (k : RealEllipticKillingStatement) (hz : g • (-Complex.I • H) = Z) : (matrix Z).det = 0 := by
  rw [← hz, r.equivariant, hc.initial k, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Finset.prod_eq_zero (Finset.mem_univ (Sum.inl none)) (by simp [EllipticAxes.frequency, extend]), mul_zero, zero_mul]

theorem Meets.sectionData (k : RealEllipticKillingStatement) (s : RealEllipticSingularStatement)
    (r : Realization ρ U V matrix) (a : Actions ρ matrix U V S A τ F)
    (ha : StrictAnti w) (hp : ∀ i, 0 < w i) (hc : CartanDual w H)
    {h : G} (hd : Represents D h H) (hr : τ (h • (-Complex.I • H)) = h • (-Complex.I • H))
    (p : Principal E) (ho : Meets S D E) :
    ∃ (q : G) (Z : algebra m), S q = q ∧ h • (-Complex.I • H) = q • Z ∧
      SectionData matrix τ F (-Complex.I • H) Z (scaled w) (rescale m) := by
  obtain ⟨q,Z,hq,hz,hd'⟩ := ho
  have he := hd.translate k r hd'
  have hr' : τ Z = Z := by
    rw [he, a.real_smul r, hq] at hr
    exact MulAction.injective q hr
  have hz' := singular r (g := q⁻¹ * h) hc k (Z := Z) (by rw [mul_smul, he, inv_smul_smul])
  have hf' : F Z = Z := by
    apply r.faithful
    ext i j
    rw [a.diagramLie, s m E Z p hz hz']
  exact ⟨q,Z,hq,he,p.sectionData hz k ha hp hc τ F hr' hf'⟩

variable {ι : Point (X m) →* G} {φ : Wall m → SL →* G}

theorem Meets.twisted (k : RealEllipticKillingStatement) (s : RealEllipticSingularStatement)
    (l : Lemmas.{u,0}) (d : Data ρ ι φ U V matrix) (a : Actions ρ matrix U V S A τ F)
    {N : Subgroup G} (hn : N ≤ Subgroup.normalizer ι.range) (cover : OppositeCover U N V)
    (ha : StrictAnti w) (hp : ∀ i, 0 < w i) (hc : CartanDual w H)
    {h : G} (hd : Represents D h H) (hr : τ (h • (-Complex.I • H)) = h • (-Complex.I • H))
    (hf : F (h • (-Complex.I • H)) = h • (-Complex.I • H))
    (p : Principal E) (ho : Meets S D E) :
    ∃ (b : Word m (count m)) (e : Fin (count m) ≃ Upper m),
      (∀ t, act b t.castSucc (coroot (b t).val) = coroot (e t)) ∧
      remaining (act b (Fin.last _)) = ∅ ∧ Trivial ι φ S A (-Complex.I • H) h b := by
  obtain ⟨q,Z,hq,he,sc⟩ := ho.sectionData k s d.lie a ha hp hc hd hr p
  obtain ⟨b,e,hb,hl⟩ := longest l.word m
  exact ⟨b,e,hb,hl,EllipticVector.twisted l d a sc hn cover q h hq he (by rwa [← he]) b e hb hl⟩

/-- For a differential represented by `iW`, meeting the coadjoint section is equivalent to
placing `W` in the real orbit of the Lie algebra section. -/
theorem meets_iff (k : RealEllipticKillingStatement) (r : Realization ρ U V matrix)
    {W : algebra m} (hd : D = killingForm ℂ (algebra m) (Complex.I • W)) :
    Meets S D E ↔ ∃ (q : G) (Z : algebra m), S q = q ∧ Slice E Z ∧ q • Z = W := by
  constructor
  · rintro ⟨q,Z,hq,hz,hz'⟩
    refine ⟨q,Z,hq,hz,?_⟩
    have he : q • (Complex.I • Z) = Complex.I • W := by
      apply nondegenerate k
      intro T
      rw [← hz'.eq k r, hd]
    rw [scalar r] at he
    exact smul_right_injective _ Complex.I_ne_zero he
  rintro ⟨q,Z,hq,hz,rfl⟩
  refine ⟨q,Z,hq,hz,fun T => ?_⟩
  rw [hd, ← scalar r, invariant k r]

end EllipticSingular

end Langlands.Endoscopy.Real
