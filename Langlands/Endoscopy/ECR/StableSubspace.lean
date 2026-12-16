import Langlands.Endoscopy.ECR.DerivativeRank

/-! # A twisted Jacquet diagram on stable formal characters -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet DerivativeRank
open scoped Classical
universe w
variable {U I J R B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (F : Module.End ℕ (U →₀ ℕ)) (s : I ↪ U) (t : J ↪ U)

namespace DerivativeRank

/-- Complex linear extension of the derivative on natural multiplicities. -/
def complexEnd : Module.End ℂ (U →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun a => toComplex (F (Finsupp.single a 1))

private theorem toComplex_add (x y : U →₀ ℕ) : toComplex (x+y) = toComplex x + toComplex y := by
  ext a
  simp [toComplex]

theorem complexEnd_apply (v : U →₀ ℕ) : complexEnd F (toComplex v) = toComplex (F v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [toComplex]
  | add x y hx hy => rw [toComplex_add, map_add, hx, hy, map_add, toComplex_add]
  | single a n =>
    rw [complexEnd, toComplex, Finsupp.mapRange_single, Finsupp.linearCombination_single,
      ← Finsupp.smul_single_one a n, map_smul]
    ext b
    simp [toComplex, Finsupp.smul_apply]

theorem power_single (a : U) (k : ℕ) :
    (complexEnd F ^ k) (Finsupp.single a 1) = toComplex ((F ^ k) (Finsupp.single a 1)) := by
  induction k with
  | zero => simp [toComplex, Finsupp.mapRange_single]
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, complexEnd_apply,
      Module.End.mul_apply]

/-- The same input and output coordinates as for the ambient space of the
ordinary endoscopic comparison. -/
theorem project_divided (k : ℕ) (p : I) :
    Finsupp.lcomapDomain (R := ℂ) t t.injective
      (divided (complexEnd F) k (Finsupp.single (s p) 1)) = coeff F k s t p := by
  rw [divided, LinearMap.smul_apply, power_single, map_smul, coeff]

def packet (L : PairedPacket I B) : U →₀ ℂ := ∑ i, Finsupp.single (s (L.label i)) 1

theorem project_packet (L : PairedPacket I B) :
    Finsupp.lcomapDomain (R := ℂ) s s.injective (packet s L) = L.packetVector 0 := by
  simp only [packet, map_sum, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_single,
    PairedPacket.packetVector, AddChar.map_zero_eq_one, one_smul]

end DerivativeRank

/-- Twisted transfer is only defined on a submodule invariant under the
complex extension of the ordinary derivative. -/
structure StableSubspace where
  stable : Submodule ℂ (U →₀ ℂ)
  invariant : ∀ v ∈ stable, complexEnd F v ∈ stable
  W : Type w
  [add : AddCommGroup W]
  [scalars : Module ℂ W]
  K : Module.End ℂ W
  T : stable →ₗ[ℂ] W
  injective : Function.Injective T
  commutes : ∀ v, T ((complexEnd F).restrict invariant v) = K (T v)

attribute [instance] StableSubspace.add StableSubspace.scalars

namespace StableSubspace
variable {F s t} {r : R ↪ U} {L : PairedPacket I B} {M : PairedPacket J C}
    (A : StableSubspace F)

def read (j : J ↪ U) : A.stable →ₗ[ℂ] (J →₀ ℂ) :=
  (Finsupp.lcomapDomain j j.injective).comp A.stable.subtype

theorem read_divided (hL : packet s L ∈ A.stable) (j : J ↪ U) (k : ℕ) :
    A.read j (divided ((complexEnd F).restrict A.invariant) k ⟨packet s L, hL⟩) =
      ∑ i, coeff F k s j (L.label i) := by
  rw [read, LinearMap.comp_apply, divided, LinearMap.smul_apply, Module.End.pow_restrict,
    map_smul, Submodule.subtype_apply, LinearMap.coe_restrict_apply]
  change Finsupp.lcomapDomain (R := ℂ) j j.injective
    (divided (complexEnd F) k (packet s L)) = _
  simp only [packet, map_sum, project_divided]

/-- Use the two endpoint transfers and the twisted derivative calculation
to construct all the ordinary coefficient comparisons at once. -/
def diagram (hL : packet s L ∈ A.stable) (hM : packet t M ∈ A.stable) (r : R ↪ U)
    (k : ℕ) (ε : ℂ) (x y : A.W) (hx : A.T ⟨packet s L, hL⟩ = x)
    (hy : A.T ⟨packet t M, hM⟩ = y) (ht : divided A.K k x = ε • y)
    (hz : divided A.K (k+1) x = 0) :
    TwistedJacquet L M (coeff F k s t) (coeff F (k+1) s r) k ε where
  V := A.stable
  W := A.W
  ordinary := (complexEnd F).restrict A.invariant
  twisted := A.K
  transfer := A.T
  injective := A.injective
  intertwines := A.commutes
  start := ⟨packet s L, hL⟩
  finish := ⟨packet t M, hM⟩
  source := x
  target := y
  source_eq := hx
  target_eq := hy
  top := ht
  above := hz
  read := A.read t
  readNext := A.read r
  read_finish := project_packet t M
  read_top := A.read_divided hL t k
  read_above := A.read_divided hL r (k+1)

end StableSubspace
end Langlands.Endoscopy.ECR
