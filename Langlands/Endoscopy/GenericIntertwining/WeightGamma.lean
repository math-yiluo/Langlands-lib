import Langlands.Endoscopy.GenericIntertwining.WallGamma
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof

/-! # The full gamma product on the separating weights -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open CommonClosureGammaAnalytic Langlands.Endoscopy.LocalFactor
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable

universe u v b
namespace PairAssembly
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    (x : PairAssembly.{u,v} F E m) {B : Type b}
    {pair : B → Pair.{u,v} F E} (hc : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    {ex : B → ℂ → ℂ} {w : List B} {A : Pair.{u,v} F E} {s : ℂ}
    (Φ : GeometricFrobenius F E) (z : ℂ)

def atFrobenius : Conventions.{u,v} F E := ⟨x.e, x.ε, x.system, x.ψ, x.μ, Φ⟩

theorem Grade.dual (h : Grade pair ex w A s) :
    Grade (fun β => (pair β).dual) (fun β t => -ex β t) w A.dual (-s) where
  iso := by
    obtain ⟨e⟩ := h.iso
    exact ⟨(WeilDeligneRepresentation.dualEquiv e).symm.trans
      (Correspondence.AssemblyDual.dualDirectSumEquiv _)⟩
  shift i t := by rw [h.shift, neg_mul]

private theorem prod_ratio (l : List B) (a b c : B → ℂ) :
    (l.map fun i => a i * b i / c i).prod =
      (l.map a).prod * (l.map b).prod / (l.map c).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ih, div_mul_div_comm]
    rw [mul_mul_mul_comm (a i) (b i)]

/-- Use the dual direct sum for the Euler factor at the reflected argument. -/
theorem Grade.gamma (h : Grade pair ex w A s) (hA : A.toFiniteRepresentation.IsContinuous)
    (Ψ : GeometricFrobenius F E) :
    (w.map fun β => (x.atFrobenius Φ).gamma (pair β) (hc β) (ex β z)).prod =
      (x.atFrobenius Ψ).gamma A hA (s * z) := by
  have hp (β : B) : (x.atFrobenius Φ).gamma (pair β) (hc β) (ex β z) =
      weightEpsilon x pair hc ex Φ z 0 β *
        weightL (fun β => (pair β).dual) (fun β t => -ex β t) Φ z 1 β /
        weightL pair ex Φ z 0 β := by
    rw [Conventions.gamma_eq]
    simp only [atFrobenius, weightEpsilon, weightL, zero_add, sub_eq_add_neg]
  rw [List.map_congr_left (fun β _ => hp β), prod_ratio, h.epsilon x hc Φ z 0 hA Ψ,
    h.dual.euler Φ z 1 Ψ, h.euler Φ z 0 Ψ, Conventions.gamma_eq, zero_add, neg_mul, sub_eq_add_neg]
  rfl

variable {x} {d : Direction m} {r : Root m}

theorem Groups.gamma (h : x.Groups pair ex d r w) :
    (w.map fun β => (x.atFrobenius Φ).gamma (pair β) (hc β) (ex β z)).prod =
      ((x.grades r).map fun a => a.eval (slope d r * z)).prod := by
  rcases r with ⟨a,b⟩ | i
  · rw [Grade.gamma x hc Φ z h (PairExchange.first F E (x.pair a b)).cont (x.pair a b).Φ]
    simp only [grades, PairExchange.grades, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ShahidiGrade.eval, Nat.cast_one, one_mul]
    rfl
  · obtain ⟨u, v, rfl, hu, hv⟩ := h
    rw [List.map_append, List.prod_append,
      hu.gamma x hc Φ z (PairMaximal.first F E (x.block i)).cont (x.block i).Φ,
      hv.gamma x hc Φ z (x.block i).second.cont (x.block i).Φ, mul_assoc]
    simp only [grades, PairMaximal.grades, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ShahidiGrade.eval, Nat.cast_one, Nat.cast_ofNat, one_mul]
    rfl

private theorem prod_flat {l : List (Root m)} {parts : Root m → List B}
    (f : B → ℂ) (h : ∀ r ∈ l, ((parts r).map f).prod =
      ((x.grades r).map fun a => a.eval (slope d r * z)).prod) :
    ((l.map fun r => (x.line d r).weyl x.lam).prod : ℂˣ).val⁻¹ *
      ((l.flatMap parts).map f).prod = (x.coefficients d x.grades l z).prod := by
  induction l with
  | nil => simp [coefficients]
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      h i List.mem_cons_self, Units.val_mul, mul_inv, mul_mul_mul_comm,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rfl

namespace WeylWeights
variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] {D P : Parabolic G}
    {a : Lift D P} {l : List (Root m)} {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    (W : x.WeylWeights a d l k ι η)

/-- The full same-Levi gamma product scaled by the inverse Weyl constant
is the ordered Shahidi product for the actual ground-field grades. -/
theorem wallGamma_shahidi (z : ℂ) :
    (W.line.weyl x.lam : ℂ)⁻¹ * W.wallGamma W.constants.conventions D.toLevi a.pullback z =
      (x.coefficients d x.grades l z).prod := by
  have he : (fun β => blockExponent W.wt β (W.twist z)) =
      (fun β => blockExponent W.wt β W.direction * z) := by
    funext β
    simp only [blockExponent, twist, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  have hw := nilradicalWeights_sdiff W.faithful W.standard W.relative a W.matrix_eq
    W.source_weights W.target_weights
  change nilradicalWeights W.frame W.L D.toLevi.P \ _ = _ at hw
  rw [W.decomposes.weyl, wallGamma, hw, ← Finset.prod_map_toList, (W.order.map _).prod_eq]
  apply prod_flat
  intro r hr
  simp only [congrFun he]
  exact (W.grades r hr).gamma W.cont W.Φ z

end WeylWeights
end PairAssembly
end Langlands.Endoscopy.GenericIntertwining
