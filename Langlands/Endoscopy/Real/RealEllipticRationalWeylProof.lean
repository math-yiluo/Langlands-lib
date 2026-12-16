import Langlands.Endoscopy.Real.RealEllipticRationalWeylStatement
import Langlands.Endoscopy.Real.RealEllipticComplexificationProof
import Langlands.Endoscopy.Real.RealEllipticStableProof

/-! # Scalar extension of the normalizer of compact elliptic rotations -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes

variable {m : ℕ}

private theorem scale_circle_apply (u : CompactElliptic m) (x : Pairs m) (i : Half m) :
    scale (includeCircle m u) x i =
      ((u i : ℂ) * (x i).1, star (u i : ℂ) * (x i).2) := by
  change ((u i : ℂ) * (x i).1, ((u i)⁻¹ : Circle).val * (x i).2) = _
  rw [Circle.coe_inv_eq_conj, Complex.star_def]

variable (A : Pairs m ≃ₗ[ℂ] Pairs m)
    (hc : ∀ (u : CompactElliptic m) (x : Pairs m),
      A (scale (includeCircle m u) x) = scale (includeCircle m u) (A x))

include hc in
/-- The half-turn on pair `i` fixes the kernel of evaluation at `i`. -/
private theorem pair_eq (i : Half m) (x y : Pairs m) (h : x i = y i) : A x i = A y i := by
  let u : CompactElliptic m := Pi.mulSingle i (-1)
  have hfix : scale (includeCircle m u) (x - y) = x - y := by
    funext j
    rw [scale_circle_apply]
    by_cases hj : j = i
    · simp [hj, h]
    · apply Prod.ext <;> simp [u, Pi.mulSingle_eq_of_ne hj]
  have he := congrFun (hc u (x - y)) i
  rw [hfix, scale_circle_apply] at he
  have hz : A (x - y) i = 0 := by
    apply Prod.ext
    · apply CharZero.eq_neg_self_iff.mp
      simpa [u] using congrArg Prod.fst he
    · apply CharZero.eq_neg_self_iff.mp
      simpa [u] using congrArg Prod.snd he
  rwa [map_sub, Pi.sub_apply, sub_eq_zero] at hz

include hc in
/-- On each pair the identity and a quarter-turn span all diagonal actions. -/
private theorem commute_scale (a : Points m) (x : Pairs m) :
    A (scale a x) = scale a (A x) := by
  let q : CompactElliptic m := fun _ => ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  funext i
  let c := ((a i).val + ((a i)⁻¹).val) / 2
  let b := ((a i).val - ((a i)⁻¹).val) / 2 / Complex.I
  have hb : b * Complex.I = ((a i).val - ((a i)⁻¹).val) / 2 := div_mul_cancel₀ _ Complex.I_ne_zero
  have formula (y : Pairs m) : scale a y i = (c • y + b • scale (includeCircle m q) y) i := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, scale_circle_apply,
      show (q i : ℂ) = Complex.I from rfl, Complex.star_def, Complex.conj_I]
    apply Prod.ext
    · change (a i).val * (y i).1 = c * (y i).1 + b * (Complex.I * (y i).1)
      rw [← mul_assoc b, hb]
      unfold c
      ring
    · change ((a i)⁻¹).val * (y i).2 = c * (y i).2 + b * (-Complex.I * (y i).2)
      rw [neg_mul, mul_neg, ← mul_assoc b, hb]
      unfold c
      ring
  rw [pair_eq A hc i _ _ (formula x), map_add, map_smul, map_smul, hc, formula (A x)]

namespace ComplexChart

variable {d : ℝˣ} {s : PairSigns m} {e : Chart d s} (E : ComplexChart e)

/-- The centralizer of the compact rotations in the full complex orthogonal group. -/
theorem centralizer_compact_rotations :
    Subgroup.centralizer ((E.rotate.comp (includeCircle m)).range : Set (full m (complexUnit d))) =
      E.rotate.range := by
  ext g
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hg
    let A := E.coord.symm.trans (g.val.trans E.coord)
    have hc (u : CompactElliptic m) (x : Pairs m) :
        A (scale (includeCircle m u) x) = scale (includeCircle m u) (A x) := by
      obtain ⟨v, rfl⟩ := E.coord.surjective x
      change E.coord (g.val (E.coord.symm (scale _ (E.coord v)))) =
        scale _ (E.coord (g.val (E.coord.symm (E.coord v))))
      rw [← E.rotate_apply, E.coord.symm_apply_apply, E.coord.symm_apply_apply, ← E.rotate_apply]
      exact congrArg (fun k : full m (complexUnit d) => E.coord (k.val v))
        (hg (E.rotate (includeCircle m u)) ⟨u, rfl⟩).symm
    have hi : E.Intertwines E g := by
      intro a
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      apply E.coord.injective
      change A (scale a (E.coord x)) = E.coord ((E.rotate a).val (g.val x))
      rw [commute_scale A hc, E.rotate_apply]
      simp [A]
    obtain ⟨a, ha, _⟩ := realEllipticStable m d s s e e E E g hi
    have ht : E.transition E = 1 := by
      apply Subtype.ext
      exact LinearEquiv.ext fun x => E.coord.injective (E.transition_apply E x)
    exact ⟨a, by rw [ha, ht, one_mul]⟩
  · rintro ⟨a, rfl⟩ _ ⟨u, rfl⟩
    rw [MonoidHom.comp_apply, ← map_mul, ← map_mul, mul_comm]

private theorem normalizes_compact {n : full m d} {g : full m (complexUnit d)}
    (hg : ExtendsReal g n) (hn : n ∈ Subgroup.normalizer e.rotate.range) :
    g ∈ Subgroup.normalizer (E.rotate.comp (includeCircle m)).range := by
  have lift (a b : CompactElliptic m) (h : n * e.rotate a = e.rotate b * n) :
      g * E.rotate (includeCircle m a) = E.rotate (includeCircle m b) * g := by
    apply (hg.mul (E.rotate_real a)).eq
    rw [h]
    exact (show ExtendsReal _ _ from E.rotate_real b).mul hg
  intro x
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := (hn (e.rotate a)).mp ⟨a, rfl⟩
    refine ⟨b, ?_⟩
    simp only [MonoidHom.comp_apply]
    rw [lift a b (by rw [hb, inv_mul_cancel_right]), mul_inv_cancel_right]
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := (Subgroup.mem_normalizer_iff''.mp hn (e.rotate b)).mp ⟨b, rfl⟩
    refine ⟨a, ?_⟩
    apply mul_left_cancel (a := g)
    simp only [MonoidHom.comp_apply] at hb ⊢
    rw [lift a b (by rw [ha, ← mul_assoc, mul_inv_cancel_left]), hb, inv_mul_cancel_right]

end ComplexChart

end EllipticPlanes

/-- An orthogonal normalizer of compact rotations extends to one of complex rotations. -/
theorem realEllipticRationalWeyl : RealEllipticRationalWeylStatement := by
  intro m d s e E n hn
  obtain ⟨F⟩ := realEllipticComplexification m d s (e.conjugate n)
  have hg : ExtendsReal (E.transition F) n := by
    intro x
    simpa only [Chart.conjugate_transport] using E.transition_real F rfl x
  refine ⟨E.transition F, hg, ?_⟩
  rw [← E.centralizer_compact_rotations]
  exact Subgroup.le_normalizer_of_normal_subgroupOf (Subgroup.centralizer_le_normalizer _)
    (E.normalizes_compact hg hn)

end Langlands.Endoscopy.Real
