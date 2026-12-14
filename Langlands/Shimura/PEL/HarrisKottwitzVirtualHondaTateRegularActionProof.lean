import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateRegularAction

/-! # Computing the joint centralizer in regular coordinates -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {K M A R : Type} [Field K] [Field M] [Ring A] [Ring R]
    [Algebra K M] [Algebra K A]

private theorem polyLift (j : M →ₐ[K] A) (g : M)
    (hreg : ∀ x : A, Commute x (j g) → ∃ d : ℕ, ∃ c : Fin d → K, x = ∑ i, c i • (j g) ^ (i : ℕ))
    (x : A) (hx : Commute x (j g)) :
    ∃ d : ℕ, ∃ c : Fin d → K, j (∑ i, algebraMap K M (c i) * g ^ (i : ℕ)) = x := by
  obtain ⟨d, c, hc⟩ := hreg x hx
  exact ⟨d, c, by simp only [map_sum, map_mul, AlgHom.commutes, map_pow, hc, Algebra.smul_def]⟩

set_option maxHeartbeats 800000 in
theorem virtualRegularAction (j : M →ₐ[K] A) (g : M) (ρ : M →+* R) [Module M A]
    {m : ℕ} (b : Module.Basis (Fin m) M A) : VirtualRegularActionStatement j g ρ b := by
  intro hr hreg hρ hc δ
  let U : A →+* Module.End M A :=
    { toFun := fun a =>
        { toFun := fun x => a * x
          map_add' := mul_add a
          map_smul' := fun t x => by simp only [RingHom.id_apply, hr, mul_assoc] }
      map_zero' := by ext x; exact zero_mul x
      map_add' := fun x y => by ext a; exact add_mul x y a
      map_one' := by ext x; exact one_mul x
      map_mul' := fun x y => by ext a; exact mul_assoc x y a }
  let e := LinearMap.toMatrixAlgEquiv b
  let T : Module.End M A →+* Matrix (Fin m) (Fin m) R := ρ.mapMatrix.comp e.toRingHom
  have hT : Function.Injective T := by
    intro x y he
    apply e.injective
    exact Matrix.ext fun i k => hρ (congrArg (fun Z => Z i k) he)
  have hs (t : M) : T (algebraMap M (Module.End M A) t) = δ t := by
    change ρ.mapMatrix (e (algebraMap M (Module.End M A) t)) = Matrix.scalar (Fin m) (ρ t)
    rw [e.commutes]
    change ρ.mapMatrix (Matrix.scalar (Fin m) t) = _
    simp [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero ρ)]
  let L := T.comp U
  have hK (t : K) : L (algebraMap K A t) = δ (algebraMap K M t) := by
    rw [← hs]
    apply congrArg T
    ext x
    change algebraMap K A t * x = (algebraMap K M t) • x
    rw [hr, j.commutes, Algebra.commutes]
  have hcomm (a : A) (t : M) : Commute (δ t) (L a) := by
    rw [← hs]
    exact (show Commute (algebraMap M _ t) (U a) from Algebra.commutes _ _).map T
  refine ⟨L, fun a i k => ?_, hK, hcomm, fun f => ⟨?_, ?_⟩⟩
  · exact congrArg ρ (LinearMap.toMatrixAlgEquiv_apply b (U a) i k)
  · rintro ⟨t, rfl⟩
    exact ⟨(Commute.all g t).map δ, fun a => (hcomm a t).symm⟩
  rintro ⟨hg, hL⟩
  have hδ (k : Fin m) (t : M) : Commute (δ t) f := by
    let : Nontrivial A := ⟨b k, 0, b.ne_zero k⟩
    obtain ⟨d, c, he⟩ := polyLift j g hreg (j t) ((Commute.all t g).map j)
    rw [← j.injective he, map_sum]
    change _ * f = f * _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow, ← hK]
    exact ((hL _).mul_left (hg.pow_left _)).eq
  have hf (i k : Fin m) : ∃ t, ρ t = f i k := by
    apply (hc _).mpr
    intro a
    have H := congrArg (fun Z => Z i k) (hδ k a).eq
    change (Matrix.scalar (Fin m) (ρ a) * f) i k = (f * Matrix.scalar (Fin m) (ρ a)) i k at H
    change ρ a * f i k = f i k * ρ a
    simpa only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] using H
  choose w hw using hf
  obtain ⟨u, hu⟩ := e.surjective (Matrix.of w)
  have huf : T u = f := by
    change ρ.mapMatrix (e u) = f
    rw [hu]
    exact Matrix.ext hw
  have hm (a : A) : a * u 1 = u a := by
    have h : U a * u = u * U a := by
      apply hT
      rw [map_mul, map_mul, huf]
      exact (hL a).eq
    have ha := LinearMap.congr_fun h 1
    change a * u 1 = u (a * 1) at ha
    rwa [mul_one] at ha
  have hz : Commute (u 1) (j g) := by
    have H := u.map_smul g (1 : A)
    rw [hr, hr, one_mul, ← hm (j g)] at H
    exact H.symm
  obtain ⟨d, c, he⟩ := polyLift j g hreg (u 1) hz
  refine ⟨∑ i, algebraMap K M (c i) * g ^ (i : ℕ), ?_⟩
  rw [← hs, ← huf]
  apply congrArg T
  ext a
  change (∑ i, algebraMap K M (c i) * g ^ (i : ℕ)) • a = u a
  rw [hr, he, hm]

end Langlands.Shimura.PEL.KottwitzPointCount
