import Langlands.AbelianScheme.HomFiniteFreeFieldProof
import Langlands.AbelianScheme.HomTateInjectiveStatement
import Langlands.AbelianScheme.AlgClosedPointDivisibility
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AbelianScheme.Tate.PrimeAdicSeparation
import Mathlib.RingTheory.TensorProduct.Free

/-! # Injectivity and saturation of the integral Tate comparison -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.AbelianScheme

open Tate.PrimeAdic

variable {k : Type u} [Field k]
variable (A B : AbelianScheme (Spec (CommRingCat.of k))) (ℓ : ℕ) [Fact ℓ.Prime]

local notation "sClosure" => Langlands.GroupScheme.toAlgebraicClosure k
local notation "T" => Over.mk sClosure

private theorem exists_integral_representative {M : Type v} [AddCommGroup M]
    (x : ℤ_[ℓ] ⊗[ℤ] M) :
    ∃ (f : M) (y : ℤ_[ℓ] ⊗[ℤ] M), x = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] f + (ℓ : ℤ_[ℓ]) • y := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a f
    have h : (ℓ : ℤ_[ℓ]) ∣ a - (a.zmodRepr : ℤ_[ℓ]) := by
      have hmem := a.sub_zmodRepr_mem
      rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := h
    have ha : a = (a.zmodRepr : ℤ_[ℓ]) + ℓ * c := by
      calc
        a = a - (a.zmodRepr : ℤ_[ℓ]) + a.zmodRepr := (sub_add_cancel _ _).symm
        _ = _ := by rw [hc, add_comm]
    have hrep : (a.zmodRepr : ℤ_[ℓ]) ⊗ₜ[ℤ] f =
        (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (a.zmodRepr • f) := by
      calc
        (a.zmodRepr : ℤ_[ℓ]) ⊗ₜ[ℤ] f =
            (a.zmodRepr • (1 : ℤ_[ℓ])) ⊗ₜ[ℤ] f := by simp [nsmul_eq_mul]
        _ = _ := TensorProduct.smul_tmul _ _ _
    refine ⟨a.zmodRepr • f, c ⊗ₜ[ℤ] f, ?_⟩
    calc
      a ⊗ₜ[ℤ] f = ((a.zmodRepr : ℤ_[ℓ]) + ℓ * c) ⊗ₜ[ℤ] f :=
        congrArg (· ⊗ₜ[ℤ] f) ha
      _ = _ := by rw [TensorProduct.add_tmul, hrep, TensorProduct.smul_tmul', smul_eq_mul]
  · intro x y hx hy
    obtain ⟨f, x', rfl⟩ := hx
    obtain ⟨g, y', rfl⟩ := hy
    exact ⟨f + g, x' + y', by rw [TensorProduct.tmul_add, smul_add, add_add_add_comm]⟩

private theorem homTateMap_dvd_prime (hℓ : (ℓ : k) ≠ 0)
    {x : ℤ_[ℓ] ⊗[ℤ] (A ⟶ B)}
    {z : Integral A T ℓ →ₗ[ℤ_[ℓ]] Integral B T ℓ}
    (hx : homTateMap A B ℓ x = (ℓ : ℤ_[ℓ]) • z) :
    ∃ y, x = (ℓ : ℤ_[ℓ]) • y := by
  obtain ⟨f, y, hxy⟩ := exists_integral_representative ℓ x
  have hmap : map T ℓ f = (ℓ : ℤ_[ℓ]) • (z - homTateMap A B ℓ y) := by
    rw [smul_sub, eq_sub_iff_add_eq]
    rw [hxy, _root_.map_add, _root_.map_smul, homTateMap_tmul, one_smul] at hx
    exact hx
  have heval (b : Integral B T ℓ) :
      evaluation B T ℓ 1 ((ℓ : ℤ_[ℓ]) • b) = 0 := by
    have hzero : PadicInt.toZModPow 1 (ℓ : ℤ_[ℓ]) = 0 := by
      change (ℓ : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow 1)
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]
    rw [evaluation_smul, hzero, zero_smul]
  have hs : Function.Surjective (evaluation A T ℓ 1) := by
    apply GroupScheme.Tate.PrimeAdic.evaluation_surjective_of_pow
    exact algClosedPointDivisibility _ A (AlgebraicClosure k) sClosure ℓ
      (by simpa using (map_ne_zero (algebraMap k (AlgebraicClosure k))).mpr hℓ)
  have hf : f ∈ LinearMap.ker (homTorsionRestriction (A := A) (B := B) T (ℓ ^ 1)) := by
    apply LinearMap.mem_ker.mpr
    funext a
    obtain ⟨b, rfl⟩ := hs a
    change levelMapLinear T ℓ f 1 (evaluation A T ℓ 1 b) = 0
    rw [← evaluation_map, hmap, LinearMap.smul_apply, heval]
  rw [homTorsionRestriction_ker_algebraicClosure A B (ℓ ^ 1)
    (pow_pos (Fact.out : ℓ.Prime).pos 1) (by simpa only [pow_one] using hℓ)] at hf
  obtain ⟨g, hg⟩ := hf
  change ((ℓ ^ 1 : ℕ) : ℤ) • g = f at hg
  rw [pow_one] at hg
  refine ⟨(1 : ℤ_[ℓ]) ⊗ₜ[ℤ] g + y, ?_⟩
  rw [hxy, ← hg, smul_add, TensorProduct.tmul_smul]
  simp only [Nat.cast_smul_eq_nsmul]

/-- The prime-adic comparison is injective with torsion-free cokernel over
every field in which the chosen prime is nonzero. -/
theorem homTateInjective : HomTateInjectiveStatement.{u} := by
  intro k _ A B ℓ _ hℓ
  let t := Over.mk (Langlands.GroupScheme.toAlgebraicClosure k)
  have := (homFiniteFreeField k A B).1
  have : ConnectedSpace B.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton B.X.hom
  obtain ⟨g, hg⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    B.X.hom inferInstance inferInstance
  have hunit : IsUnit (ℓ : Γ(Spec (CommRingCat.of k), ⊤)) := by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  obtain ⟨⟨e⟩, _⟩ :=
    geometricPrimeAdicRank _ B g hg ℓ hunit (AlgebraicClosure k)
      (Langlands.GroupScheme.toAlgebraicClosure k)
  have : Module.Free ℤ_[ℓ] (Integral B t ℓ) := Module.Free.of_equiv e
  let F := homTateMap A B ℓ
  let p : ℤ_[ℓ] := ℓ
  have hp : p ≠ 0 := PadicInt.irreducible_p.ne_zero
  have hpow (n : ℕ) (x : ℤ_[ℓ] ⊗[ℤ] (A ⟶ B)) (h : F x = 0) :
      ∃ y, x = p ^ n • y := by
    induction n generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
        obtain ⟨y, rfl⟩ := homTateMap_dvd_prime A B ℓ hℓ
          (z := 0) (by simpa only [smul_zero] using h)
        have hy : F y = 0 := by
          have h' : F (p • y) = 0 := h
          rw [map_smul] at h'
          exact (smul_eq_zero.mp h').resolve_left hp
        obtain ⟨w, hw⟩ := ih y hy
        exact ⟨w, by rw [hw, pow_succ', mul_smul]⟩
  constructor
  · apply F.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    change F x = 0 at hx
    let b := Module.Free.chooseBasis ℤ_[ℓ] (ℤ_[ℓ] ⊗[ℤ] (A ⟶ B))
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    apply (PadicInt.ext_of_toZModPow).mp
    intro n
    obtain ⟨y, hy⟩ := hpow n x hx
    have hdvd : p ^ n ∣ b.repr x i := ⟨b.repr y i, by rw [hy, map_smul]; rfl⟩
    have hz : PadicInt.toZModPow n (b.repr x i) = 0 := by
      change b.repr x i ∈ RingHom.ker (PadicInt.toZModPow n)
      rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simpa using hz
  · apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro a q hq
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    apply PrimeAdicSeparation.eq_zero_of_smul_eq_zero (p := ℓ) ?_ ha hq
    intro q hq
    obtain ⟨z, rfl⟩ := (LinearMap.range F).mkQ_surjective q
    change p • (LinearMap.range F).mkQ z = 0 at hq
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨x, hx⟩ := hq
    obtain ⟨y, hy⟩ := homTateMap_dvd_prime A B ℓ hℓ hx
    change F x = p • z at hx
    rw [hy, map_smul] at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨y, smul_right_injective _ hp hx⟩

#print axioms exists_integral_representative
#print axioms homTateMap_dvd_prime
#print axioms homTateInjective

end Langlands.AbelianScheme
