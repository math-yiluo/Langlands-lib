import Langlands.Endoscopy.Weighted.AdjacentPinningShift

/-! # The two adjacent normalizer ratios and the corner sign -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.Adjacent
open Matrix Principal
open scoped MatrixGroups

variable {G I U V P K : Type*} [Group G] [CommGroup U] [CommGroup V] [CommGroup P]
  [CommGroup K] {h : G} {i : I} {C : TorusComplex G U V} {a : G →* MulAut K}
  {s : RootSigns G I} {r : s.Coordinates a C}

/-- One distinguished coordinate in the auxiliary torus. -/
def entry (i : I) (x : K) : I → K := by
  classical
  exact fun j => if j = i then x else 1

/-- Residual second-coroot factor together with its auxiliary coordinate. -/
def CornerValue (R : Adjacent U P) (i : I) (δ : K →* P) (k : K)
    (u : U × (I → K)) : Prop :=
  (∃ t, u.1 = R.highest t * R.b (δ k)) ∧ u.2 = entry i k

variable [Fintype I]

theorem corrected_corner (R : Adjacent U P) (δ : K →* P) (k : K)
    (v : V) (f : I → K → K) (y : G → U)
    (hn : ∀ j, s.neg h j = true ↔ j = i) (hb : s.back h i = i) (ha : ∀ t, a h t = t)
    (hv : r.root i v = k) (hd : ∀ t, r.coroot i t = R.highest (δ t))
    (hy : ∃ t, y h = R.highest t * R.b (δ k)) :
    R.CornerValue i δ k ((r.correctedFill v f y).1 h) := by
  classical
  obtain ⟨t,ht⟩ := hy
  constructor
  · refine ⟨δ (f i k) * t,?_⟩
    change r.inversion h (fun j => f j (r.root j v)) * y h = _
    rw [r.inversion_at h i hn,hd,hv,ht,map_mul,mul_assoc]
  · funext j
    change (if s.neg h j then (r.root j (C.act₁ h v))⁻¹ else 1) = _
    by_cases hj : j = i
    · subst j
      simp [entry,hn,r.reflected_value h i hn hb ha,hv]
    · simp [hn,hj,entry]

section Matrices
variable {E A J : Type*} [Field E] [Group J] [MulDistribMulAction G J]
  {R : Adjacent U (A → Eˣ)} {j : U →* J} {φ : (A → SL(3,E)) →* J}

/-- The rank-two homomorphism carries the two simple coroot tuples to
the chosen coordinates on the torus. -/
structure Matrices (R : Adjacent U (A → Eˣ)) (j : U →* J) (φ : (A → SL(3,E)) →* J) : Prop where
  first : ∀ x, φ (fun i => FoldedLift.firstCoroot (x i)) = j (R.a x)
  second : ∀ x, φ (fun i => FoldedLift.secondCoroot (x i)) = j (R.b x)

namespace Matrices
open FoldedLift
variable (D : R.Matrices j φ)
include D

theorem diagonal (x : A → Eˣ) : φ (fun i => FoldedLift.highest (x i)) = j (R.highest x) := by
  rw [Adjacent.highest,MonoidHom.mul_apply,map_mul,← D.first,← D.second,← map_mul]
  exact congrArg φ (funext fun i => (simple_product (x i)).symm)

variable (hj : Function.Injective j) {g n m : J} {y : U}
  (hy : j y = normalizerRatio h n m g) (hn : n = φ (fun _ => longest E))
include hj hy hn

/-- Positive pinning, with the factor two from the symmetric square. -/
theorem positive [CharZero E] (c : (A → Eˣ) × (A → Eˣ))
    (hm : g * m * (h • g)⁻¹ = φ (fun i => rescale ![c.1 i * c.2 i,c.2 i,1]
      (pinned E (reflection E)))) :
    y = R.highest ((fun _ => twoUnit E) / (c.1 * c.2)) := by
  have he : g * m * (h • g)⁻¹ = j (R.highest (c.1 * c.2 / (fun _ => twoUnit E))) * n := by
    rw [hm,hn,← D.diagonal,← map_mul]
    exact congrArg φ (funext fun i => folded_reflection (c.1 i) (c.2 i))
  apply hj
  rw [hy,← inv_div,map_inv,map_inv,normalizerRatio]
  calc
    _ = n * (g * m * (h • g)⁻¹)⁻¹ := by group
    _ = _ := by rw [he]; group

/-- Negative pinning, with the corner copy of the rank-one group. -/
theorem negative (c : A → Eˣ)
    (hm : g * m * (h • g)⁻¹ = φ (fun i => corner (rescale ![c i,1] (reflection E)))) :
    y = R.highest c⁻¹ * R.b (fun _ => -1) := by
  have he : g * m * (h • g)⁻¹ = j (R.highest c) * φ (fun _ => corner (reflection E)) := by
    rw [hm,← D.diagonal,← map_mul]
    apply congrArg φ
    funext i
    rw [ordinary_reflection,map_mul,corner_diagonal,Pi.mul_apply]
  have hl : n = j (R.b (fun _ => -1)) * φ (fun _ => corner (reflection E)) := by
    rw [hn,← D.second,← map_mul]
    exact congrArg φ (funext fun _ => corner_lift E)
  apply hj
  rw [hy,normalizerRatio,mul_comm (R.highest _),map_mul,map_inv,map_inv]
  calc
    _ = n * (g * m * (h • g)⁻¹)⁻¹ := by group
    _ = _ := by rw [he,hl]; group

end Matrices
end Matrices
end Langlands.Endoscopy.Weighted.WeylCup.Adjacent
