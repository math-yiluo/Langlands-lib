import Langlands.Endoscopy.Real.ProductGlobalization

/-! # Identification of the standard real sum at prescribed weights -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL Weil.Archimedean NumberField

universe u w

variable {s : Shape} {D : RealData.{w} s} {k : s.I → ℕ} {x y : RealSum}

/-- The portion of discreteness determined by the specified Weil matrices alone. -/
def WeightModel (s : Shape) (k : s.I → ℕ) (x : RealSum) : Prop :=
  ∃ a : Rows s RealLabels, x = assemble a ∧ ∀ i, Model (s.kind i) (k i) (a i)

private theorem class_eq {n : ℕ} {ρ σ : LRep .archimedean RealWeil n}
    (hz : ∀ z, ρ.val (RealWeil.ofComplex z) = σ.val (RealWeil.ofComplex z))
    (hj : ρ.val RealWeil.j = σ.val RealWeil.j) : lClassOf ρ = lClassOf σ := by
  apply congrArg lClassOf
  apply Subtype.ext
  apply MonoidHom.ext
  intro w
  change RealWeil at w
  rcases w with ⟨z, _ | _⟩
  · exact hz z
  · have h : ((z, true) : RealWeil) = RealWeil.ofComplex z * RealWeil.j := by
      change (z, true) = ((z * 1 * 1, true) : RealWeil)
      simp
    rw [h, map_mul, map_mul, hz, hj]

theorem Model.unique {c : Kind} {l : ℕ} {a b : RealLabels c.rank}
    (ha : Model c l a) (hb : Model c l b) : a = b := by
  cases c with
  | line ε =>
    obtain ⟨ρ, rfl, hz, hj⟩ := ha
    obtain ⟨σ, rfl, hz', hj'⟩ := hb
    apply class_eq (fun z => (hz z).trans (hz' z).symm)
    apply Units.ext
    ext i j
    fin_cases i
    fin_cases j
    exact hj.trans hj'.symm
  | orthogonal | symplectic =>
    obtain ⟨ρ, rfl, hz, hj⟩ := ha
    obtain ⟨σ, rfl, hz', hj'⟩ := hb
    exact class_eq (fun z => Units.ext ((hz z).trans (hz' z).symm))
      (Units.ext (hj.trans hj'.symm))

theorem WeightModel.unique (hx : WeightModel s k x) (hy : WeightModel s k y) : x = y := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  exact congrArg assemble (funext fun i => (ha i).unique (hb i))

theorem Discrete.weightModel (h : Discrete D x k) : WeightModel s k x := h.realization

/-- The two marked images need not even coincide for equality as standard GL sums. -/
theorem Discrete.unique {E : RealData s} (hx : Discrete D x k) (hy : Discrete E y k) : x = y :=
  hx.weightModel.unique hy.weightModel

theorem identification (D : RealData s) : IdentificationStatement D :=
  fun _ _ _ hx hy _ => hx.unique hy

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K] {H : Setting s K}
  {g : Lift H} {v : InfinitePlace K}

/-- Componentwise realization already fixes the localization of the formal sum. -/
theorem AtWeights.weightModel (h : AtWeights g v k) : WeightModel s k (g.atReal v) := by
  refine ⟨fun i => H.infinity v _ (g.row i), ?_, h⟩
  unfold Lift.atReal Lift.sum localize assemble
  rw [Multiset.map_map]
  rfl

theorem AtWeights.eq_of_discrete (h : AtWeights g v k) (hx : Discrete D x k) : g.atReal v = x :=
  h.weightModel.unique hx.weightModel

theorem AtWeights.distinguished {P : Problem D} (h : AtWeights g v P.initial) :
    g.atReal v = P.phi := h.eq_of_discrete P.atDistinguished

end Langlands.Endoscopy.Real.ProductGlobalization
