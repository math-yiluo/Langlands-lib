import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayIntegralDual
import Langlands.AbelianScheme.Tate.AwayWeilReflection
import Langlands.AbelianScheme.Tate.GeometricAdelicRankProof
import Langlands.AbelianScheme.Tate.FieldRationalFaithfulnessProof

/-! # Rational Weil duality away from the residue characteristic -/

noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Global

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

private theorem cancel_rat {U : Type*} [AddCommGroup U] [Module ℚ U]
    {n : ℕ} (hn : 0 < n) {x y : U} (h : n • x = n • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [inv_smul_smul₀ hnq] using congrArg (fun z => (n : ℚ)⁻¹ • z) h

private theorem rational_bijective {L F X Y Z V W U : Type*}
    [CommRing L] [CommRing F] [AddCommGroup X] [Module L X]
    [AddCommGroup Y] [AddCommGroup Z] [Module L Z]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [Module ℚ W]
    [AddCommGroup U] [Module F U] [Module ℚ U]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι L X) (a : L → F)
    (i : X →ₗ[ℤ] V) (j : Y →ₗ[ℤ] W) (k : Z →ₗ[ℤ] U)
    (hi : ∀ l x, i (l • x) = a l • i x) (hk : ∀ l z, k (l • z) = a l • k z)
    (kinj : Function.Injective k)
    (di : ∀ v, ∃ n : ℕ, 0 < n ∧ ∃ x, n • v = i x)
    (dj : ∀ w, ∃ n : ℕ, 0 < n ∧ ∃ y, n • w = j y)
    (dk : ∀ u, ∃ n : ℕ, 0 < n ∧ ∃ z, n • u = k z)
    (e : Y ≃+ (X →+ Z)) (B : V →ₗ[F] W →ₗ[F] U)
    (hB : ∀ x y, B (i x) (j y) = k (e y x)) : Function.Bijective B.flip := by
  classical
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    obtain ⟨n, hn, y, hy⟩ := dj w
    have he : e y = 0 := by
      ext x
      apply kinj
      rw [← hB, ← hy, map_nsmul]
      have hz : B (i x) w = 0 := LinearMap.congr_fun hw (i x)
      rw [hz, smul_zero, AddMonoidHom.zero_apply, map_zero]
    rw [map_eq_zero_iff e e.injective] at he
    apply cancel_rat hn
    rw [hy, he, map_zero, smul_zero]
  · intro f
    choose d hd z hz using fun t => dk (f (i (b t)))
    let n := ∏ t, d t
    have hn : 0 < n := Finset.prod_pos fun t _ => hd t
    have hall (x : X) : ∃ u, n • f (i x) = k u := by
      have hx : x ∈ Submodule.span L (Set.range b) := b.span_eq ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        obtain ⟨m, hm⟩ : d t ∣ n := Finset.dvd_prod_of_mem d (Finset.mem_univ t)
        exact ⟨m • z t, by rw [hm, mul_comm, mul_smul, hz, map_nsmul]⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨u, hu⟩ := hx
        obtain ⟨v, hv⟩ := hy
        exact ⟨u + v, by rw [map_add, map_add, smul_add, hu, hv, map_add]⟩
      | smul l x _ hx =>
        obtain ⟨u, hu⟩ := hx
        exact ⟨l • u, by rw [hi, map_smul, smul_comm, hu, hk]⟩
    choose g hg using hall
    let G : X →+ Z := {
      toFun := g
      map_zero' := kinj (by rw [← hg, map_zero, map_zero, smul_zero, map_zero])
      map_add' := fun x y => kinj (by rw [← hg, map_add k, ← hg, ← hg, map_add, map_add, smul_add]) }
    obtain ⟨y, hy⟩ := e.surjective G
    let w := (n : ℚ)⁻¹ • j y
    have hw : n • w = j y := by
      rw [← Nat.cast_smul_eq_nsmul ℚ]
      exact smul_inv_smul₀ (by exact_mod_cast hn.ne') _
    have he (x : X) : B (i x) w = f (i x) := by
      apply cancel_rat hn
      rw [← map_nsmul, hw, hB, hy]
      exact (hg x).symm
    refine ⟨w, LinearMap.ext fun v => ?_⟩
    obtain ⟨m, hm, x, hx⟩ := di v
    apply cancel_rat hm
    rw [← map_nsmul, ← map_nsmul, hx]
    exact he x

variable {k : Type u} [Field k] [IsAlgClosed k]
    {A : AbelianScheme (Spec (CommRingCat.of k))}
    (P : Prerequisites.{u}) (W : DualWitness A)
    (compatibility : RelativeFiniteWeilTransitionStatement.{u})
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k))
    {p : ℕ} {g : ℕ} (dim : A.HasRelativeDimension g)
    (hu : ∀ n : ℕ, 0 < n → n.Coprime p → IsUnit (n : Γ(Spec (CommRingCat.of k), ⊤)))
    [Fact p.Prime] {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

local notation "D" => W.dual P
local notation "T" => Over.mk s
local notation "R" => Γ((T).left, ⊤)
local notation "J" => (fun n : ℕ => Nat.Coprime n p)
local notation "Af" => PrimeToFiniteAdeles p
local notation "Q" => awayAdelicWeilBilinearMap P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle W.evaluation
  compatibility T hAway
local notation "MX" => GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
local notation "MY" => GroupScheme.Tate.primeToFiniteAdeleModule (D).toGrp T hAway
local notation "MZ" => TateTwist.Divisibility.primeToFiniteAdeleModule R hAway

/-- The rational away Weil pairing identifies the Tate module of the dual
with the twist-valued linear dual over the away adeles. -/
def rationalDuality :
    letI := MX
    letI := MY
    letI := MZ
    Tate.RationalAwayAt (D) s p ≃ₗ[Af]
      (Tate.RationalAwayAt A s p →ₗ[Af] TateTwist.Divisibility.RationalAway R p) := by
  letI := MX
  letI := MY
  letI := MZ
  let c := Classical.choice (((Tate.geometricAdelicRank _ A g dim).2 p hu Ω s).1)
  let b := (Pi.basisFun (PrimeToProfiniteIntegerRing p) (Fin (2 * g))).map c
  let B : Tate.RationalAwayAt A s p →ₗ[Af] Tate.RationalAwayAt (D) s p →ₗ[Af]
      TateTwist.Divisibility.RationalAway R p := Q
  refine LinearEquiv.ofBijective B.flip (rational_bijective b
    (fun l => (PrimeToRationalProfiniteIntegerAdeleComparison.integralEquiv hAway l : Af))
    (GroupScheme.Tate.toRational A.toGrp T J) (GroupScheme.Tate.toRational (D).toGrp T J)
    (TateTwist.Divisibility.toRational R J) ?_ ?_
    (TateTwist.Divisibility.away_toRational_injective R p)
    Tate.exists_nsmul_eq_one_tmul Tate.exists_nsmul_eq_one_tmul Tate.exists_nsmul_eq_one_tmul
    (integralDuality P W compatibility s dim hu) B ?_)
  · exact fun a x => (GroupScheme.Tate.primeToFiniteAdeleAction_integral_tmul A.toGrp T hAway a 1 x).symm
  · exact fun a z => (TateTwist.Divisibility.primeToFiniteAdeleAction_integral_tmul R hAway a 1 z).symm
  · exact rationalWeilBilinearMap_toRational P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle W.evaluation
      compatibility T J

theorem rationalDuality_apply (y : Tate.RationalAwayAt (D) s p) (x : Tate.RationalAwayAt A s p) :
    rationalDuality P W compatibility s dim hu hAway y x = Q x y := rfl

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway
