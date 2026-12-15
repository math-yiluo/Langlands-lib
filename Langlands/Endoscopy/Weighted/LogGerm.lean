import Langlands.LocalField.ResidueNormalizedMetricProof
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Algebra.Group.Units

/-! # Logarithmic germs on split tori and their constant terms -/

noncomputable section
open Filter Topology Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.LogGerm

universe u

/-- Points of a split torus in a basis of its characters. -/
abbrev Torus (F : Type u) [Field F] (I : Type) := I → Fˣ

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I J : Type} [Fintype I] [Fintype J]

/-- Evaluate an integral character in split coordinates. -/
def eval (α : I → ℤ) (a : Torus F I) : Fˣ := ∏ i, a i ^ α i

/-- Independence of the roots in the real character space. -/
def Permitted (S : Finset (I → ℤ)) {n : ℕ} (α : Fin n → I → ℤ) : Prop :=
  (∀ i, α i ∈ S) ∧ LinearIndependent ℝ (fun i j => (α i j : ℝ))

/-- Empty products give the constant one. The logarithm is totalized at zero. -/
def monomial {n : ℕ} (α : Fin n → I → ℤ) (a : Torus F I) : ℂ :=
  ∏ i, (Real.log (residueNormalizedAbsoluteValue F
    ((eval (α i) a : F) - (eval (α i) a : F)⁻¹)) : ℂ)

/-- Positive-length products, before taking germs. -/
def products (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : Finset (I → ℤ)) : Set (Torus F I → ℂ) :=
  {u | ∃ n : ℕ, 0 < n ∧ ∃ α : Fin n → I → ℤ, Permitted S α ∧ u = monomial α}

/-- The positive part, at the level of representatives. -/
def positiveSpan (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : Finset (I → ℤ)) :=
  Submodule.span ℂ (products F S)

/-- The full span, at the level of representatives. -/
def logSpan (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : Finset (I → ℤ)) :=
  Submodule.span ℂ (insert 1 (products F S))

/-- Equality near one off the root walls. -/
def GenericEq (S : Finset (I → ℤ)) (f g : Torus F I → ℂ) : Prop :=
  ∀ᶠ a in 𝓝 (1 : Torus F I), (∀ α ∈ S, eval α a ≠ 1) → f a = g a

/-- Membership in the full span as a germ. -/
def IsLogGerm (S : Finset (I → ℤ)) (u : Torus F I → ℂ) : Prop :=
  ∃ v ∈ logSpan F S, GenericEq S u v

/-- A representative with constant coefficient `c`, modulo generic equality. -/
def HasConstantTerm (S : Finset (I → ℤ)) (u : Torus F I → ℂ) (c : ℂ) : Prop :=
  ∃ v ∈ positiveSpan F S, GenericEq S u (fun a => c + v a)

/-- Constants meet the positive part trivially as germs. -/
def SeparatesConstants (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : Finset (I → ℤ)) : Prop :=
  ∀ c : ℂ, ∀ v ∈ positiveSpan F S, GenericEq S (fun _ => c) v → c = 0

/-- The local properties of the distance to one used in the estimates. -/
def IsRadius (d : Torus F I → ℝ) : Prop :=
  (∀ a, 0 ≤ d a) ∧ Tendsto d (𝓝 1) (𝓝 0)

/-- Intersect this set with a neighborhood of one to get an admissible domain for `c > 0`. -/
def domain (S : Finset (I → ℤ)) (d : Torus F I → ℝ) (c : ℝ) : Set (Torus F I) :=
  {a | ∀ α ∈ S, c * d a < residueNormalizedAbsoluteValue F ((eval α a : F) - 1)}

/-- At a fixed exponent both the constant and the neighborhood may depend on `c`. -/
def SavingAt (S : Finset (I → ℤ)) (d : Torus F I → ℝ) (r : ℝ) (f : Torus F I → ℂ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ a in 𝓝 1, a ∈ domain S d c → ‖f a‖ ≤ C * d a ^ r

/-- Equivalence of functions modulo power-saving errors. -/
def Equivalent (S : Finset (I → ℤ)) (d : Torus F I → ℝ) (f g : Torus F I → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ SavingAt S d r (f - g)

/-- Uniqueness modulo errors on the logarithmic span, in the zero form of II.3.1(2). -/
def UniqueModuloError (S : Finset (I → ℤ)) (d : Torus F I → ℝ) : Prop :=
  ∀ u : Torus F I → ℂ, IsLogGerm S u → Equivalent S d u 0 → GenericEq S u 0

/-- A germ expansion with the indicated unshifted value. -/
def Expansion (S : Finset (I → ℤ)) (d : Torus F I → ℝ) (f : Torus F I → ℂ) (c : ℂ) : Prop :=
  ∃ u : Torus F I → ℂ, HasConstantTerm S u c ∧ Equivalent S d f u

/-- A positive integer invertible in the valuation ring. -/
def UnitPower (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) : Prop :=
  0 < m ∧ residueNormalizedAbsoluteValue F (m : F) = 1

/-- The root comparison, including the independence needed for permitted products. -/
def RootPullback (S : Finset (I → ℤ)) (S' : Finset (J → ℤ))
    (ξ : Torus F I →* Torus F J) (b : (J → ℤ) → I → ℤ) (m : (J → ℤ) → ℕ) : Prop :=
  (∀ α ∈ S', b α ∈ S ∧ UnitPower F (m α) ∧ ∀ a, eval α (ξ a) = eval (b α) a ^ m α) ∧
  ∀ n (α : Fin n → J → ℤ), Permitted S' α → Permitted S (b ∘ α)

/-- One-sided distance control and eventual inclusion of each admissible domain. -/
def Controls (S : Finset (I → ℤ)) (S' : Finset (J → ℤ)) (ξ : Torus F I →* Torus F J)
    (d : Torus F I → ℝ) (d' : Torus F J → ℝ) : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ᶠ a in 𝓝 1, d' (ξ a) ≤ K * d a) ∧
  ∀ c : ℝ, 0 < c → ∃ c' : ℝ, 0 < c' ∧
    ∀ᶠ a in 𝓝 1, a ∈ domain S d c → ξ a ∈ domain S' d' c'

/-- The two scalar norm comparisons used for logarithms and root walls. -/
def UnitPowerNormStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (m : ℕ), UnitPower F m →
    ∀ᶠ (x : Fˣ) in 𝓝 (1 : Fˣ),
      residueNormalizedAbsoluteValue F ((x : F) ^ m - ((x : F) ^ m)⁻¹) =
        residueNormalizedAbsoluteValue F ((x : F) - (x : F)⁻¹) ∧
      residueNormalizedAbsoluteValue F ((x : F) ^ m - 1) =
        residueNormalizedAbsoluteValue F ((x : F) - 1)

/-- Preservation of generators, the full span, and constant coefficients. -/
def LogPullbackStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I J : Type) [Fintype I] [Fintype J]
    (S : Finset (I → ℤ)) (S' : Finset (J → ℤ)) (ξ : Torus F I →* Torus F J)
    (b : (J → ℤ) → I → ℤ) (m : (J → ℤ) → ℕ), Continuous ξ → RootPullback S S' ξ b m →
    (∀ n (α : Fin n → J → ℤ), Permitted S' α →
      monomial α ∘ ξ =ᶠ[𝓝 1] monomial (b ∘ α)) ∧
    (∀ u, IsLogGerm S' u → IsLogGerm S (u ∘ ξ)) ∧
    (∀ u c, HasConstantTerm S' u c → HasConstantTerm S (u ∘ ξ) c)

/-- Transport of a bound without loss in the exponent. -/
def ErrorPullbackStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I J : Type) [Fintype I] [Fintype J]
    (S : Finset (I → ℤ)) (S' : Finset (J → ℤ)) (ξ : Torus F I →* Torus F J)
    (d : Torus F I → ℝ) (d' : Torus F J → ℝ), Continuous ξ → IsRadius d → IsRadius d' →
    Controls S S' ξ d d' → ∀ r : ℝ, 0 < r → ∀ f, SavingAt S' d' r f → SavingAt S d r (f ∘ ξ)

/-- Extraction of the two unshifted values from equality in general position. -/
def ConstantExtractionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d → UniqueModuloError S d →
    SeparatesConstants F S → ∀ f g c e, Expansion S d f c → Expansion S d g e →
    GenericEq S f g → c = e

/-- Analytic assertions for the transfer of logarithmic germs. -/
def LogGermTransferStatement : Prop :=
  UnitPowerNormStatement.{u} ∧ LogPullbackStatement.{u} ∧ ErrorPullbackStatement.{u} ∧
    ConstantExtractionStatement.{u}

section RankOne

/-- The two opposite roots in the primitive rank-one coordinate. -/
def rankOneRoots : Finset (Unit → ℤ) := {1, -1}

/-- The positive singleton family. -/
def rankOneFamily : Fin 1 → Unit → ℤ := fun _ => 1

/-- The distance in the single coordinate on the multiplicative group. -/
def rankOneRadius (a : Torus F Unit) : ℝ := residueNormalizedAbsoluteValue F ((a () : F) - 1)

private theorem continuous_distance {X : Type u} [MetricSpace X] (x : X) :
    Continuous (fun y => dist y x) := continuous_id.dist continuous_const

theorem rankOneRadius_spec : IsRadius (rankOneRadius (F := F)) := by
  obtain ⟨m, ht, hd, _⟩ := residueNormalizedMetric F
  have hc : @Continuous F ℝ m.toUniformSpace.toTopologicalSpace _
      (fun x => @dist F m.toDist x 1) := @continuous_distance F m 1
  rw [ht] at hc
  simp_rw [hd] at hc
  refine ⟨fun a => AbsoluteValue.nonneg _ _, ?_⟩
  have h : Continuous (rankOneRadius (F := F)) :=
    hc.comp (Units.continuous_val.comp (continuous_apply ()))
  simpa [rankOneRadius] using h.tendsto 1

/-- In rank one, squaring pulls each root back to its square. -/
theorem squareRoots (h2 : UnitPower F 2) :
    RootPullback rankOneRoots rankOneRoots (powMonoidHom 2 : Torus F Unit →* Torus F Unit)
      id (fun _ => 2) := by
  refine ⟨fun α hα => ⟨hα, h2, fun a => ?_⟩, fun _ _ h => h⟩
  change eval α (a ^ 2) = eval α a ^ 2
  simpa [eval] using zpow_comm (a ()) ((2 : ℕ) : ℤ) (α ())

/-- The scalar norm statement gives `K = 1` and `c' = c` in this example. -/
theorem squareControls [CharZero F] (hn : UnitPowerNormStatement.{u}) (h2 : UnitPower F 2) :
    Controls rankOneRoots rankOneRoots (powMonoidHom 2 : Torus F Unit →* Torus F Unit)
      rankOneRadius rankOneRadius := by
  have hroot : ∀ᶠ a in 𝓝 (1 : Torus F Unit), ∀ α ∈ rankOneRoots,
      residueNormalizedAbsoluteValue F ((eval α (a ^ 2) : F) - 1) =
        residueNormalizedAbsoluteValue F ((eval α a : F) - 1) := by
    apply (eventually_all_finite rankOneRoots.finite_toSet).mpr
    intro α hα
    have he : Continuous (eval (F := F) α) := by
      unfold eval
      simp only [Fintype.prod_unique]
      exact (continuous_apply (A := fun _ : Unit => Fˣ) default).zpow (α default)
    have ht : Tendsto (eval (F := F) α) (𝓝 1) (𝓝 1) := by
      simpa [eval] using he.tendsto 1
    filter_upwards [ht.eventually (hn F 2 h2)] with a ha
    rw [show eval α (a ^ 2) = eval α a ^ 2 from ((squareRoots h2).1 α hα).2.2 a,
      Units.val_pow_eq_pow_val]
    exact ha.2
  have hd : ∀ᶠ a in 𝓝 (1 : Torus F Unit), rankOneRadius (a ^ 2) = rankOneRadius a := by
    filter_upwards [hroot] with a h
    simpa [eval, rankOneRadius] using h 1 (by simp [rankOneRoots])
  refine ⟨⟨1, one_pos, ?_⟩, fun c hc => ⟨c, hc, ?_⟩⟩
  · filter_upwards [hd] with a h
    change rankOneRadius (a ^ 2) ≤ 1 * rankOneRadius a
    rw [h, one_mul]
  · filter_upwards [hd, hroot] with a h ha
    simp only [domain, Set.mem_ofPred_eq, powMonoidHom_apply]
    intro hdom α hα
    rw [h, ha α hα]
    exact hdom α hα

/-- Apply the four assertions to the squaring map, including the passage from
an expansion on the target to an equality of unshifted values on comparison. -/
theorem rankOneSquare [CharZero F] (h : LogGermTransferStatement.{u}) (h2 : UnitPower F 2) :
    ((monomial rankOneFamily : Torus F Unit → ℂ) ∘ (fun a => a ^ 2) =ᶠ[𝓝 1]
      monomial rankOneFamily) ∧
    ∀ (f g : Torus F Unit → ℂ) (c e : ℂ),
      UniqueModuloError rankOneRoots (rankOneRadius (F := F)) → SeparatesConstants F rankOneRoots →
      Expansion rankOneRoots rankOneRadius f c → Expansion rankOneRoots rankOneRadius g e →
      GenericEq rankOneRoots (fun a => f (a ^ 2)) g → c = e := by
  obtain ⟨hn, hp, he, hx⟩ := h
  let ξ : Torus F Unit →* Torus F Unit := powMonoidHom 2
  have hc : Continuous ξ := continuous_pow 2
  have hr := rankOneRadius_spec (F := F)
  obtain ⟨hprod, _, hct⟩ := hp F Unit Unit rankOneRoots rankOneRoots ξ id (fun _ => 2)
    hc (squareRoots h2)
  constructor
  · apply hprod 1 rankOneFamily
    refine ⟨fun _ => by simp [rankOneFamily, rankOneRoots], linearIndependent_unique_iff.mpr ?_⟩
    intro hzero
    simpa [rankOneFamily] using congrFun hzero ()
  · rintro f g c e hu hs ⟨u, hcu, r, hrpos, hfu⟩ hg hfg
    refine hx F Unit rankOneRoots rankOneRadius hr hu hs (f ∘ ξ) g c e
      ⟨u ∘ ξ, hct u c hcu, r, hrpos, ?_⟩ hg hfg
    exact he F Unit Unit rankOneRoots rankOneRoots ξ rankOneRadius rankOneRadius hc hr hr
      (squareControls hn h2) r hrpos (f - u) hfu

end RankOne
end Langlands.Endoscopy.Weighted.LogGerm
