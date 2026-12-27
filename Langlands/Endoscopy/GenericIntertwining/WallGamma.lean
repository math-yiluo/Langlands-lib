import Langlands.Endoscopy.GenericIntertwining.OppositeGamma
import Langlands.Endoscopy.GenericIntertwining.WeilDeligneProductProof
import Langlands.Endoscopy.GenericIntertwining.PinningFactor
import Langlands.Endoscopy.GenericIntertwining.LambdaPowersProof
import Langlands.Endoscopy.GenericIntertwining.AdjacentFrame

/-! # Opposite additive characters in an unnormalized wall comparison -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

namespace ArthurNormalization.Conventions

variable (C : Conventions.{u,v} F E)

/-- Change only the additive character and the proof of self-duality. -/
def opposite : Conventions.{u,v} F E where
  e := C.e
  ε := C.ε
  hε := C.hε
  ψ := oppositeCharacter F E C.ψ
  μ := oppositeMeasure F E C.ψ C.μ
  Φ := C.Φ

variable {A B : Pair.{u,v} F E} (hA : A.toFiniteRepresentation.IsContinuous)
    (hB : B.toFiniteRepresentation.IsContinuous) (ω : weilSubgroup F E)
    (hω : reciprocityUnits F C.e E ω = -1)

include hω in
theorem gamma_opposite_character (i : WeilDeligneRepresentation.Equiv A.dual B) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.gamma A hA s * C.opposite.gamma B hB (-s) *
      (rankOneFactor C B hB (-s) * rankOneFactor C A hA s) = 1 := by
  let b : GradedPair.{u,v} F E := ⟨1, by decide, B, hB⟩
  let δ := GradedPair.det F E ω b
  have hd : δ ^ 2 = 1 := determinant_sq_of_neg_one F C.e C.ε C.hε E C.ψ C.μ.val ω hω
    (underlyingClass F E B hB)
  filter_upwards [C.gamma_pair hA hB i] with s hs
  have he : C.half A hA s * C.half B hB (-s) = δ := by
    have h := weilDeligneProduct F C.e C.ε C.hε E C.ψ C.μ ω hω B A hB hA
      (oppositeDual i) C.Φ (-s + 1/2)
    rw [show 1 - (-s + 1/2) = s + 1/2 by ring, mul_comm] at h
    exact h
  have hg : C.opposite.gamma B hB (-s) = (δ : ℂ) * C.gamma B hB (-s) := by
    have h := GradedPair.grade_opposite F E C.e C.ε C.hε C.ψ C.μ C.Φ ω hω b (-s)
    simp only [GradedPair.grade, ShahidiGrade.eval, b, Nat.cast_one, one_mul] at h
    exact h
  rw [hg, mul_left_comm (C.gamma A hA s) (δ : ℂ), mul_assoc (δ : ℂ), hs,
    ← Units.val_mul (C.half A hA s), he, ← Units.val_mul, ← sq, hd, Units.val_one]

end ArthurNormalization.Conventions

namespace PairAssembly.WeylWeights

variable {G : Type*} [Group G] [TopologicalSpace G] {D P : Parabolic G} {m : ℕ}
    {w : Lift D P} {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    (W : x.WeylWeights w d l k ι η) {Q R : LeviParabolic D.M}

def wallGamma (C : Conventions.{u,v} F E) (Q R : LeviParabolic D.M) (z : ℂ) : ℂ :=
  ∏ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
    C.gamma (W.pair β) (W.cont β) (blockExponent W.wt β (W.twist z))

theorem wallGamma_reverse (C : Conventions.{u,v} F E) (h : W.OppositeWeights Q R) (z : ℂ) :
    W.wallGamma C R Q z =
      ∏ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
        C.gamma (W.pair (-β)) (W.cont (-β)) (-blockExponent W.wt β (W.twist z)) := by
  symm
  refine Finset.prod_equiv (Equiv.neg _) h ?_
  intro β _
  simp only [Equiv.neg_apply, blockExponent, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem exponent_tendsto {β : Weight W.n} (hβ : blockExponent W.wt β W.direction ≠ 0) :
    Tendsto (fun z => blockExponent W.wt β (W.twist z)) (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) := by
  have he : (fun z => blockExponent W.wt β (W.twist z)) =
      (fun z => blockExponent W.wt β W.direction * z) := by
    funext z
    simp only [blockExponent, twist, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [he]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun z => blockExponent W.wt β W.direction * z) := by fun_prop
    simpa only [mul_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_ne_zero hβ hz

/-- The reciprocal corrections model a choice of scale on the two tests.
The reverse gamma factors use the opposite additive character. -/
theorem wallGamma_product (h : W.OppositeWeights Q R)
    (hd : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      blockExponent W.wt β W.direction ≠ 0 ∧
        Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))))
    (c : ℂˣ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ((c : ℂ) * W.wallGamma W.constants.conventions Q R z) *
      ((↑(c⁻¹) : ℂ) * W.wallGamma W.constants.conventions.opposite R Q z) *
      W.wallProduct Q R z = 1 := by
  let C := W.constants.conventions
  have hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      let s := blockExponent W.wt β (W.twist z)
      C.gamma (W.pair β) (W.cont β) s * C.opposite.gamma (W.pair (-β)) (W.cont (-β)) (-s) *
        (rankOneFactor C (W.pair (-β)) (W.cont (-β)) (-s) *
          rankOneFactor C (W.pair β) (W.cont β) s) = 1 := by
    refine (eventually_all_finset _).mpr fun β hb => ?_
    obtain ⟨ht, ⟨i⟩⟩ := hd β hb
    exact (W.exponent_tendsto ht).eventually
      (C.gamma_opposite_character (W.cont β) (W.cont (-β)) W.ω W.neg i)
  filter_upwards [hp] with z hz
  rw [mul_mul_mul_comm, Units.mul_inv, one_mul, W.wallGamma_reverse _ h, wallGamma, wallProduct,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one hz

end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
