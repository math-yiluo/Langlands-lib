import Langlands.Endoscopy.GenericIntertwining.WeightLine
import Langlands.Endoscopy.Parameter.SumGammaProof

/-! # Grouping the inverted weights of the Arthur line by maximal grades -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne Langlands.LocalFactor.CommonClosureGamma
open Langlands.Endoscopy.LocalFactor
open ClassicalTits ClassicalWeight ClassicalFold ClassicalPinned ArthurNormalization
open CoTempered.WeylInversions (move)
open RelativeInversions PadicLift Filter InversionProduct SignedPermutation ClassicalTable
open scoped Classical

universe u v b t

namespace PairAssembly

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    (x : PairAssembly.{u,v} F E m) {B : Type b}
    (pair : B → Pair.{u,v} F E) (hc : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (ex : B → ℂ → ℂ)

/-- A list of weight spaces in a single graded piece. This includes the
empty list when the graded piece vanishes. -/
structure Grade (w : List B) (A : Pair.{u,v} F E) (s : ℂ) : Prop where
  iso : Nonempty (WeilDeligneRepresentation.Equiv A
    (WeilDeligneRepresentation.directSum (fun i : Fin w.length => pair (w.get i))))
  shift : ∀ i : Fin w.length, ∀ z, ex (w.get i) z = s * z

private theorem list_prod {w : List B} (f : B → ℂ) :
    (w.map f).prod = ∏ i : Fin w.length, f (w.get i) := by
  conv => lhs; rw [← List.ofFn_get w, List.map_ofFn, List.prod_ofFn]
  rfl

private theorem epsilon_sum {r : ℕ} (A : Pair.{u,v} F E) (hA : A.toFiniteRepresentation.IsContinuous)
    (P : Fin r → Pair.{u,v} F E) (hP : ∀ i, (P i).toFiniteRepresentation.IsContinuous)
    (e : WeilDeligneRepresentation.Equiv A (WeilDeligneRepresentation.directSum P))
    (Φ : GeometricFrobenius F E) (s : ℂ) :
    conditionalEpsilonValue F x.e x.ε x.system E x.ψ x.μ.val A hA Φ s =
      ∏ i, conditionalEpsilonValue F x.e x.ε x.system E x.ψ x.μ.val (P i) (hP i) Φ s := by
  have h := underlyingClass_of_equiv_directSum F E A P hA hP e
  simp only [conditionalEpsilonValue, quotientValue_eq_of_equiv F E e,
    quotientValue_directSum, h, Finset.prod_mul_distrib]
  congr 1
  unfold conditionalDeligneValue
  rw [map_sum]
  let T := NonabelianSystem.valueAddHom F x.ε x.system.2.1 E x.ψ x.μ.val
  exact congrArg Additive.toMul (map_sum T
    (fun i => virtualTwist F E s (underlyingClass F E (P i) (hP i))) Finset.univ)

variable (Φ : GeometricFrobenius F E) (z t : ℂ)

def weightL (β : B) : ℂ := pairL F E (pair β) Φ (t + ex β z)

def weightEpsilon (β : B) : ℂ :=
  conditionalEpsilonValue F x.e x.ε x.system E x.ψ x.μ.val (pair β) (hc β) Φ (t + ex β z)

variable {pair ex} {w : List B} {A : Pair.{u,v} F E} {s : ℂ}

theorem Grade.euler (h : Grade pair ex w A s) (Ψ : GeometricFrobenius F E) :
    (w.map (weightL pair ex Φ z t)).prod = (pairDenominator F E A Ψ (t + s * z))⁻¹ := by
  obtain ⟨e⟩ := h.iso
  rw [list_prod, pairDenominator, WeilDeligne.kernelOperator_eq_of_coset A (inertia F E)
    (frobenius_coset F E Φ Ψ)]
  change _ = pairL F E A Φ (t + s * z)
  rw [Langlands.Endoscopy.Parameter.pairL_eq_of_equiv F E e, pairL_directSum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [weightL, h.shift]

theorem Grade.epsilon (h : Grade pair ex w A s) (hA : A.toFiniteRepresentation.IsContinuous)
    (Ψ : GeometricFrobenius F E) :
    (w.map (weightEpsilon x pair hc ex Φ z t)).prod =
      (conditionalEpsilonValue F x.e x.ε x.system E x.ψ x.μ.val A hA Ψ (t + s * z) : ℂ) := by
  obtain ⟨e⟩ := h.iso
  rw [list_prod, conditionalEpsilonValue_eq_of_frobenius F x.e x.ε x.system E x.ψ x.μ.val A hA Φ Ψ,
    epsilon_sum x A hA _ (fun i => hc (w.get i)) e, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [weightEpsilon, h.shift]

variable (d : Direction m) (pair ex)

/-- Exchange has the induced tensor grade. A sign change has that grade
and the second, at twice the shift. -/
def Groups : Root m → List B → Prop
  | .inl (a, b), w => Grade pair ex w (PairExchange.first F E (x.pair a b)).pair (d.slope a b)
  | .inr i, w => ∃ u v, w = u ++ v ∧
      Grade pair ex u (PairMaximal.first F E (x.block i)).pair (d.val i) ∧
      Grade pair ex v (x.block i).second.A (2 * d.val i)

variable {x d pair ex} {r : Root m}

theorem Groups.factors (h : x.Groups pair ex d r w) :
    (w.map (weightL pair ex Φ z t)).prod = (x.line d r).L z t ∧
    (w.map (weightEpsilon x pair hc ex Φ z t)).prod = (x.line d r).epsilon z t := by
  rcases r with ⟨a,b⟩ | i
  · exact ⟨Grade.euler Φ z t h (x.pair a b).Φ,
      Grade.epsilon x hc Φ z t h (PairExchange.first F E (x.pair a b)).cont (x.pair a b).Φ⟩
  · obtain ⟨u, v, rfl, hu, hv⟩ := h
    simp only [List.map_append, List.prod_append, hu.euler Φ z t (x.block i).Φ,
      hv.euler Φ z t (x.block i).Φ,
      hu.epsilon x hc Φ z t (PairMaximal.first F E (x.block i)).cont (x.block i).Φ,
      hv.epsilon x hc Φ z t (x.block i).second.cont (x.block i).Φ, mul_assoc,
      line, PairMaximal.line, mul_inv, GradedPair.epsilon, and_self]

private theorem prod_by_step {l : List (Root m)} {parts : Root m → List B} {s : Finset B}
    (h : s.toList.Perm (l.flatMap parts)) (f : B → ℂ) (g : Root m → ℂ)
    (hg : ∀ r ∈ l, ((parts r).map f).prod = g r) :
    (∏ j ∈ s, f j) = (l.map g).prod := by
  rw [← Finset.prod_map_toList, (h.map f).prod_eq]
  clear h
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      hg i List.mem_cons_self, ih (fun r hr => hg r (List.mem_cons_of_mem _ hr))]

open PadicClassical

variable {k : Kind} {n : ℕ} {ι : Type t} [Fintype ι]

/-- Direct sums and shifts on the graded pieces suffice for the complete
local-factor part of the decomposition, even for singular twists. -/
theorem decomposes_weightLine (x : PairAssembly.{u,v} F E m)
    (Φ : GeometricFrobenius F E) (a₀ : weilSubgroup F E)
    (ha₀ : reciprocityUnits F x.e E a₀ = -1) (L M : Levi k n) (S : Splitting F E x.ψ)
    (P : Weight n → Pair.{u,v} F E) (hP : ∀ β, (P β).toFiniteRepresentation.IsContinuous)
    (a : Signed n) (wt : ι → Lattice n) (τ : ℂ → ι → ℂ) {d : Direction m} {l : List (Root m)}
    (parts : Root m → List (Weight n))
    (ho : (inverted (positiveWeights L) (positiveWeights M) (move a)).toList.Perm
      (l.flatMap parts))
    (hg : ∀ r ∈ l, x.Groups P (fun β z => blockExponent wt β (τ z)) d r (parts r))
    (hr : ((inverted (labels L) (labels M) a.act).toList.map fun j =>
      rootFields (S.root x.μ (shape L j))).Perm (l.flatMap fun r => (x.line d r).roots)) :
    (weightLine ⟨x.e, x.ε, x.system, x.μ, Φ, a₀, ha₀⟩ L M S P hP a wt τ).Decomposes l
      (x.line d) := by
  let e := fun β z => blockExponent wt β (τ z)
  have hL (z t : ℂ) := prod_by_step ho (weightL P e Φ z t) (fun r => (x.line d r).L z t)
    (fun r hr => ((hg r hr).factors hP Φ z t).1)
  have hε (z t : ℂ) := prod_by_step ho (weightEpsilon x P hP e Φ z t)
    (fun r => (x.line d r).epsilon z t) (fun r hr => ((hg r hr).factors hP Φ z t).2)
  exact ⟨hr, Eventually.of_forall fun z => hL z 0, Eventually.of_forall fun z => hL z 1,
    Eventually.of_forall fun z => hε z 0⟩

end PairAssembly
end Langlands.Endoscopy.GenericIntertwining
