import Langlands.Algebra.HarishChandra.PolynomialArcHomogeneity
import Langlands.Algebra.HarishChandra.RootExponentialChart

/-!
# Scaling a generic root arc
-/

namespace Langlands.Algebra.HarishChandra.GenericRootArc

open MvPolynomial RootExponentialChart PolynomialArc
open scoped Matrix

variable {ι k A : Type*} [DecidableEq ι] [CommSemiring k] [CommRing A]

noncomputable section

/-- Coordinates on the Cartan part of a generic element. -/
def base (roots : List ι) (f : MvPolynomial ι k →+* A) (i : ι) : A :=
  if i ∈ roots then 0 else f (X i)

/-- Weight one on the directions transverse to the Cartan subalgebra. -/
def transverseWeight (roots : List ι) (i : ι) : ℕ :=
  if i ∈ roots then 1 else 0

/-- The arc with generic Cartan coordinates and generic root coordinates
multiplied by the formal parameter. -/
def arc (roots : List ι) (f : MvPolynomial ι k →+* A) (i : ι) : PowerSeries A :=
  PowerSeries.X ^ transverseWeight roots i * PowerSeries.C (f (X i))

theorem constantCoeff_arc (roots : List ι) (f : MvPolynomial ι k →+* A) (i : ι) :
    PowerSeries.constantCoeff (arc roots f i) = base roots f i := by
  by_cases hi : i ∈ roots <;> simp [arc, transverseWeight, base, hi]

variable (D : ι → Matrix ι ι k) (N : ι → ℕ)
  (roots : List ι) (f : MvPolynomial ι k →+* A)

/-- Coefficients of the chart over the ring where the arc is evaluated. -/
def matrices (i : ι) : Matrix ι ι A :=
  (D i).map (f.comp C)

/-- Evaluate a polynomial on the slice coordinates supplied by an inverse chart. -/
def sliceValue (q : MvPolynomial ι k) (active : List ι) (z : ι → PowerSeries A) :
    PowerSeries A :=
  q.eval₂ (PowerSeries.C.comp (f.comp C)) (slice active (PowerSeries.C ∘ base roots f) z)

variable {B : Type*} [CommRing B]

theorem map_base (g : A →+* B) :
    g ∘ base roots f = base roots (g.comp f) := by
  funext i
  by_cases hi : i ∈ roots <;> simp [base, hi]

theorem map_arc (g : A →+* B) :
    PowerSeries.map g ∘ arc roots f = arc roots (g.comp f) := by
  funext i
  simp [arc]

theorem map_sliceValue (g : A →+* B) (q : MvPolynomial ι k) (active : List ι)
    (z : ι → PowerSeries A) :
    PowerSeries.map g (sliceValue roots f q active z) =
      sliceValue roots (g.comp f) q active (PowerSeries.map g ∘ z) := by
  have hC : (PowerSeries.map g).comp PowerSeries.C = PowerSeries.C.comp g :=
    RingHom.ext (PowerSeries.map_C g)
  have hb : PowerSeries.map g ∘ (PowerSeries.C ∘ base roots f) =
      PowerSeries.C ∘ base roots (g.comp f) := by
    rw [← Function.comp_assoc, show PowerSeries.map g ∘ PowerSeries.C =
      PowerSeries.C ∘ g from congrArg DFunLike.coe hC, Function.comp_assoc, map_base]
  unfold sliceValue
  rw [hom_eval₂]
  change q.eval₂ ((PowerSeries.map g).comp (PowerSeries.C.comp (f.comp C)))
    (PowerSeries.map g ∘ slice active (PowerSeries.C ∘ base roots f) z) = _
  rw [map_slice, hb, ← RingHom.comp_assoc, hC, RingHom.comp_assoc]
  rfl

theorem map_solves [Fintype ι] [Algebra ℚ A] [Algebra ℚ B] (g : A →+* B)
    (active : List ι) {z : ι → PowerSeries A}
    (hz : Solves (matrices D f) N active (base roots f) (arc roots f) z) :
    Solves (matrices D (g.comp f)) N active (base roots (g.comp f))
      (arc roots (g.comp f)) (PowerSeries.map g ∘ z) := by
  have h := hz.map g (PowerSeries.map g) (PowerSeries.map_C g) (fun p hp => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hp, map_zero])
  rw [map_base, map_arc] at h
  exact h

omit [DecidableEq ι] in
private theorem fixes_scalars (s : A →+* A) (w : ι → ℕ)
    (hs : ∀ p, s (f p) = f (scaleVariables (2 : k) w p)) (c : k) :
    s (f (C c)) = f (C c) := by
  rw [hs, scaleVariables_C]

omit [DecidableEq ι] in
private theorem scales_variables (s : A →+* A) (w : ι → ℕ)
    (hs : ∀ p, s (f p) = f (scaleVariables (2 : k) w p)) (i : ι) :
    s (f (X i)) = (2 : A) ^ w i * f (X i) := by
  have htwo : f (C (2 : k)) = (2 : A) := map_ofNat (f.comp C) 2
  rw [hs, scaleVariables_X, map_mul, map_pow C, map_pow f, htwo]

private theorem map_constantCoeff (s : A →+* A) (p : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.map s p) = s (PowerSeries.constantCoeff p) := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]

private theorem rescale_C (a c : A) : PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n <;> simp

private theorem constantCoeff_rescale (a : A) (p : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.rescale a p) = PowerSeries.constantCoeff p := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    pow_zero, one_mul]

omit [DecidableEq ι] in
private theorem map_matrices (s : A →+* A) (w : ι → ℕ)
    (hs : ∀ p, s (f p) = f (scaleVariables (2 : k) w p)) :
    (fun i => (matrices D f i).map s) = matrices D f := by
  funext i
  apply Matrix.ext
  intro j l
  exact fixes_scalars f s w hs (D i j l)

variable [Fintype ι] [Algebra ℚ A]

/-- Scaling all generic coordinates scales a homogeneous polynomial evaluated
on the full Cartan slice by its total degree. -/
theorem map_sliceValue_total (hroots : roots.Nodup) (u : ι → Aˣ)
    (hdiag : ∀ i ∈ roots, ∀ j, (matrices D f i *ᵥ base roots f) j =
      if j = i then (u i : A) else 0)
    {z : ι → PowerSeries A} (hz : Solves (matrices D f) N roots (base roots f) (arc roots f) z)
    (s : A →+* A) (hs : ∀ p, s (f p) = f (scaleVariables (2 : k) (fun _ => 1) p))
    {q : MvPolynomial ι k} {d : ℕ} (hq : q.IsWeightedHomogeneous (fun _ => 1) d) :
    PowerSeries.map s (sliceValue roots f q roots z) =
      PowerSeries.C ((2 : A) ^ d) * sliceValue roots f q roots z := by
  let ψ := PowerSeries.map s
  have hB : s ∘ base roots f = (2 : A) • base roots f := by
    funext i
    by_cases hi : i ∈ roots <;>
      simp [base, hi, scales_variables f s _ hs, smul_eq_mul]
  have hY : ψ ∘ arc roots f = PowerSeries.C (2 : A) • arc roots f := by
    funext i
    simp only [ψ, arc, Function.comp_apply, map_mul, map_pow, PowerSeries.map_X,
      PowerSeries.map_C, scales_variables f s _ hs, pow_one, Pi.smul_apply, smul_eq_mul]
    ac_rfl
  have hz1 := hz.map s ψ (PowerSeries.map_C s)
    (fun p hp => by simp [ψ, map_constantCoeff, hp])
  rw [map_matrices D f s _ hs, hB, hY] at hz1
  have hz2 := hz.smul (2 : A)
  have htwo : IsUnit (2 : A) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℚ) ≠ 0)).map (algebraMap ℚ A)
  obtain ⟨_, _, huniq⟩ := existsUnique_solves (D := matrices D f) (N := N)
    roots hroots ((2 : A) • base roots f) (fun i => htwo.unit * u i)
    (fun i hi j => by
      rw [Matrix.mulVec_smul, Pi.smul_apply, hdiag i hi j]
      split_ifs <;> simp [smul_eq_mul])
    (PowerSeries.C (2 : A) • arc roots f) (fun i => by
      simp [smul_eq_mul, constantCoeff_arc])
  have hparams := (huniq _ hz1).trans (huniq _ hz2).symm
  have hC : ψ.comp (PowerSeries.C.comp (f.comp C)) = PowerSeries.C.comp (f.comp C) := by
    apply RingHom.ext
    intro c
    change ψ (PowerSeries.C (f (C c))) = PowerSeries.C (f (C c))
    rw [PowerSeries.map_C, fixes_scalars f s _ hs]
  have hbase : ψ ∘ (PowerSeries.C ∘ base roots f) =
      PowerSeries.C ∘ ((2 : A) • base roots f) := by
    funext i
    change ψ (PowerSeries.C (base roots f i)) = _
    rw [PowerSeries.map_C]
    exact congrArg PowerSeries.C (congrFun hB i)
  have hslice : ψ ∘ slice roots (PowerSeries.C ∘ base roots f) z =
      PowerSeries.C (2 : A) • slice roots (PowerSeries.C ∘ base roots f) z := by
    rw [map_slice, hbase, hparams]
    funext i
    by_cases hi : i ∈ roots <;>
      simp [slice, hi, smul_eq_mul, mul_add]
  change ψ (q.eval₂ _ _) = _
  rw [hom_eval₂, hC]
  change q.eval₂ _ (ψ ∘ slice roots (PowerSeries.C ∘ base roots f) z) = _
  rw [hslice]
  change q.eval₂ _ (fun i => PowerSeries.C (2 : A) *
    slice roots (PowerSeries.C ∘ base roots f) z i) = _
  simpa only [sliceValue, pow_one, map_pow] using
    eval₂_scale_of_isWeightedHomogeneous (PowerSeries.C.comp (f.comp C))
      (slice roots (PowerSeries.C ∘ base roots f) z) (PowerSeries.C (2 : A)) hq

/-- Scaling only the root coordinates is the same as rescaling the formal
parameter in the polynomial evaluated on the full Cartan slice. -/
theorem map_sliceValue_transverse (hroots : roots.Nodup) (u : ι → Aˣ)
    (hdiag : ∀ i ∈ roots, ∀ j, (matrices D f i *ᵥ base roots f) j =
      if j = i then (u i : A) else 0)
    {z : ι → PowerSeries A} (hz : Solves (matrices D f) N roots (base roots f) (arc roots f) z)
    (s : A →+* A) (hs : ∀ p, s (f p) = f (scaleVariables (2 : k) (transverseWeight roots) p))
    (q : MvPolynomial ι k) :
    PowerSeries.map s (sliceValue roots f q roots z) =
      PowerSeries.rescale (2 : A) (sliceValue roots f q roots z) := by
  let ψ := PowerSeries.map s
  let η := PowerSeries.rescale (2 : A)
  have hB : s ∘ base roots f = base roots f := by
    funext i
    by_cases hi : i ∈ roots <;>
      simp [base, hi, scales_variables f s _ hs, transverseWeight]
  have hY : ψ ∘ arc roots f = η ∘ arc roots f := by
    funext i
    by_cases hi : i ∈ roots <;>
      simp [ψ, η, arc, transverseWeight, hi, rescale_C, PowerSeries.rescale_X,
        scales_variables f s _ hs, mul_left_comm (PowerSeries.X : PowerSeries A), mul_assoc]
  have hz1 := hz.map s ψ (PowerSeries.map_C s)
    (fun p hp => by simp [ψ, map_constantCoeff, hp])
  rw [map_matrices D f s _ hs, hB, hY] at hz1
  have hz2 : Solves (matrices D f) N roots (base roots f) (η ∘ arc roots f) (η ∘ z) := by
    simpa using hz.map (RingHom.id _) η (rescale_C 2) (fun p hp => by
      change PowerSeries.constantCoeff (PowerSeries.rescale (2 : A) p) = 0
      rw [constantCoeff_rescale, hp])
  obtain ⟨_, _, huniq⟩ := existsUnique_solves (D := matrices D f) (N := N)
    roots hroots (base roots f) u hdiag (η ∘ arc roots f) (fun i => by
      simp [η, constantCoeff_rescale, constantCoeff_arc])
  have hparams := (huniq _ hz1).trans (huniq _ hz2).symm
  have hψ : ψ.comp (PowerSeries.C.comp (f.comp C)) = PowerSeries.C.comp (f.comp C) := by
    apply RingHom.ext
    intro c
    change ψ (PowerSeries.C (f (C c))) = PowerSeries.C (f (C c))
    rw [PowerSeries.map_C, fixes_scalars f s _ hs]
  have hη : η.comp (PowerSeries.C.comp (f.comp C)) = PowerSeries.C.comp (f.comp C) :=
    RingHom.ext fun c => rescale_C 2 (f (C c))
  have hbase : ψ ∘ (PowerSeries.C ∘ base roots f) = η ∘ (PowerSeries.C ∘ base roots f) := by
    funext i
    change ψ (PowerSeries.C (base roots f i)) = η (PowerSeries.C (base roots f i))
    rw [PowerSeries.map_C, rescale_C]
    exact congrArg PowerSeries.C (congrFun hB i)
  change ψ (q.eval₂ _ _) = η (q.eval₂ _ _)
  rw [hom_eval₂ _ _ ψ, hom_eval₂ _ _ η, hψ, hη]
  change q.eval₂ _ (ψ ∘ slice roots (PowerSeries.C ∘ base roots f) z) =
    q.eval₂ _ (η ∘ slice roots (PowerSeries.C ∘ base roots f) z)
  rw [map_slice, map_slice, hbase, hparams]

end
end Langlands.Algebra.HarishChandra.GenericRootArc
