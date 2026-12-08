import Langlands.Covering.BrylinskiDeligne.WeissmanLGroup
import Langlands.RingTheory.Coalgebra.DoubleTwistStructureMaps

/-! # Weissman's L-group for odd degree is untwisted

A twisting datum is trivial (`DoubleTwistDatum.IsTrivial`) if all its twists `σ_m(e₁, e₂)` and
`τ_e(a, b)` equal `1`. For a central double twist whose twists are trivial, the product is the
pointwise product of functions `E → H`, the comultiplication is that of `O(E) ⊗ H`, and the
antipode is `F ↦ (e ↦ S_H(F(e⁻¹)))`. For a Brylinski–Deligne cover of odd degree `n`, the class
`q` of `Q` modulo `n` vanishes on `Y_{Q,n}` (because `2Q(y) = B_Q(y, y) ∈ nℤ` and `2` is
invertible modulo `n`), so Weissman's twisting datum is trivial and the product, comultiplication
and antipode of
the coordinate algebra of his L-group over `E = Fˣ/Fˣⁿ` are those of `O(E) ⊗ O(G^∨)`, the
coordinate algebra of the naive L-group `E × G^∨`. No isomorphism of group schemes is constructed.
-/

noncomputable section

universe u v w x

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GaloisCohomology
open Langlands.RingTheory.GroupAlgebraComodule

namespace Langlands.RingTheory.GroupAlgebraComodule

/-- A twisting datum is trivial if both of its twists are: every `σ_m(e₁, e₂)` and every
`τ_e(a, b)` equals `1`. -/
def DoubleTwistDatum.IsTrivial {R : Type u} [CommRing R] {M : Type v} [AddMonoid M]
    {E : Type x} [Group E] (D : DoubleTwistDatum R M E) : Prop :=
  (∀ m e₁ e₂, D.σ m e₁ e₂ = 1) ∧ ∀ e a b, D.τ e a b = 1

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] {H : Type w} [CommRing H]
  [HopfAlgebra R H] (r : H →ₐc[R] AddMonoidAlgebra R M) {E : Type x} [Group E]
  (D : DoubleTwistDatum R M E)

/-- If every `τ_e` is trivial, the product of the double twist is the pointwise product. -/
theorem evalFibre_mul_of_τ_eq_one (hτ : ∀ e a b, D.τ e a b = 1) (e : E)
    (F G : DoubleTwist r D) :
    evalFibre r D e (F * G) = evalFibre r D e F * evalFibre r D e G := by
  rw [evalFibre_mul]
  have h : (fun a b => ((D.τ e a b : Rˣ) : R)) = fun _ _ => (1 : R) := by
    funext a b
    rw [hτ, Units.val_one]
  rw [h, twistMul_one_cocycle (isComodule_coaction r)]

variable [DecidableEq E] [Fintype E]

/-- If every `σ_m` is trivial, the comultiplication of the double twist is that of `O(E) ⊗ H`:
`Δ F = ∑_{e₁, e₂} (ι_{e₁} ⊗ ι_{e₂}) Δ_H(F(e₁ e₂))`. -/
theorem doubleTwistComul_of_σ_eq_one (hσ : ∀ m e₁ e₂, D.σ m e₁ e₂ = 1) (F : DoubleTwist r D) :
    doubleTwistComul r D F =
      ∑ e₁ : E, ∑ e₂ : E, TensorProduct.map (ofFibre r D e₁) (ofFibre r D e₂)
        (Coalgebra.comul (R := R) (evalFibre r D (e₁ * e₂) F)) := by
  rw [doubleTwistComul, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  have h : (fun m => ((D.σ m e₁ e₂ : Rˣ) : R)) = fun _ => (1 : R) := by
    funext m
    rw [hσ, Units.val_one]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h, weightScale_one]

/-- If the twisting datum is trivial, the antipode of the double twist is
`F ↦ (e ↦ S_H(F(e⁻¹)))`. -/
theorem evalFibre_doubleTwistAntipode_of_trivial (hσ : ∀ m e₁ e₂, D.σ m e₁ e₂ = 1)
    (hτ : ∀ e a b, D.τ e a b = 1) (e : E) (F : DoubleTwist r D) :
    evalFibre r D e (doubleTwistAntipode r D F) =
      HopfAlgebra.antipode R (evalFibre r D e⁻¹ F) := by
  have h : ∀ e' : E, (fun m => ((D.antipodeScalar m e' : Rˣ) : R)) = fun _ => (1 : R) := by
    intro e'
    funext m
    rw [DoubleTwistDatum.antipodeScalar, hσ, hτ, mul_one, inv_one, Units.val_one]
  rw [doubleTwistAntipode, LinearMap.sum_apply, map_sum, Finset.sum_eq_single e]
  · rw [LinearMap.comp_apply, evalFibre_ofFibre_same, LinearMap.comp_apply, LinearMap.comp_apply,
      h, weightScale_one]
  · intro e' _ he'
    rw [LinearMap.comp_apply, evalFibre_ofFibre_of_ne r D he']
  · intro h'
    exact absurd (Finset.mem_univ _) h'

end Langlands.RingTheory.GroupAlgebraComodule

namespace Langlands.Covering.BrylinskiDeligne

attribute [local instance] SplitPinning.isReduced finiteCocharacterLattice

section Quadratic

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : SplitPinning G} (Q : WeylInvariantQuadraticForm P) (n : ℕ) [NeZero n]

omit [NeZero n] in
/-- On `Y_{Q,n}`, twice the class of `Q` modulo `n` vanishes: `2Q(y) = B_Q(y, y) ∈ nℤ`. -/
theorem two_mul_congruenceQuadraticClass (y : congruenceLattice Q.form.polarBilin n) :
    2 * Dual.congruenceQuadraticClass Q.form n y = 0 := by
  rw [Dual.congruenceQuadraticClass_apply]
  have hdiv : (n : ℤ) ∣ Q.form.polarBilin (y : cocharacterLattice P.torus) y := y.2 y
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul] at hdiv
  have h2 : (2 : ZMod n) * ((Q.form (y : cocharacterLattice P.torus) : ℤ) : ZMod n) =
      ((Q.form (y : cocharacterLattice P.torus) + Q.form y : ℤ) : ZMod n) := by
    push_cast
    ring
  rw [h2, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hdiv

/-- For `n` odd, the class `q` of `Q` modulo `n` on `Y_{Q,n}/Y^sc_{Q,n}` vanishes. -/
theorem weissmanQuadraticClass_eq_zero_of_not_even (hn : ¬Even n) :
    weissmanQuadraticClass Q n = 0 := by
  have hunit : IsUnit (2 : ZMod n) := by
    have hcop : Nat.Coprime 2 n :=
      (Nat.coprime_two_left).2 (Nat.not_even_iff_odd.1 hn)
    simpa using (ZMod.unitOfCoprime 2 hcop).isUnit
  refine AddMonoidHom.ext fun m => ?_
  obtain ⟨y, rfl⟩ := Dual.modifiedDualCentreQuotient_surjective P.rootDatum Q.form n
    (Nat.pos_of_neZero n) Q.form_coreflection m
  rw [Dual.modifiedDualCentreQuadraticClass_mk, AddMonoidHom.zero_apply]
  have h := two_mul_congruenceQuadraticClass Q n y
  rw [Dual.congruenceQuadraticClass_apply] at h
  exact (hunit.mul_right_eq_zero).1 h

end Quadratic

section Datum

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable {G : GroupScheme (Spec (CommRingCat.of F.Carrier))} [IsAffineHom G.X.hom]
  {P : SplitPinning G} (Q : WeylInvariantQuadraticForm P) (n : ℕ) [NeZero n]
  (hζ : (primitiveRoots n F.Carrier).Nonempty) {k : Type v} [CommRing k]
  (χ : rootsOfUnity n F.Carrier →* kˣ) (D : Bisector Q.form) (hfair : D.IsFair P)

/-- For `n` odd, Weissman's comultiplication twist is trivial. -/
theorem weissmanTwistDatum_σ_eq_one_of_not_even (hn : ¬Even n)
    (m : weissmanCentreLattice Q n) (e₁ e₂ : UnitsModPow F.Carrier n) :
    (weissmanTwistDatum F Q n hζ χ D hfair).σ m e₁ e₂ = 1 := by
  rw [weissmanTwistDatum_σ, weissmanQuadraticClass_eq_zero_of_not_even Q n hn,
    AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero]

/-- For `n` odd, Weissman's multiplication twist is trivial. -/
theorem weissmanTwistDatum_τ_eq_one_of_not_even (hn : ¬Even n)
    (e : UnitsModPow F.Carrier n) (a b : weissmanCentreLattice Q n) :
    (weissmanTwistDatum F Q n hζ χ D hfair).τ e a b = 1 := by
  rw [weissmanTwistDatum_τ, weissmanBisectorClass_of_not_even Q n D hfair hn,
    AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero]

/-- For `n` odd, Weissman's twisting datum is trivial. -/
theorem weissmanTwistDatum_isTrivial_of_not_even (hn : ¬Even n) :
    (weissmanTwistDatum F Q n hζ χ D hfair).IsTrivial :=
  ⟨weissmanTwistDatum_σ_eq_one_of_not_even F Q n hζ χ D hfair hn,
    weissmanTwistDatum_τ_eq_one_of_not_even F Q n hζ χ D hfair hn⟩

end Datum

section LGroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable {G : GroupScheme (Spec (CommRingCat.of F.Carrier))} [IsAffineHom G.X.hom]
  {P : SplitPinning G} (Q : WeylInvariantQuadraticForm P) (n : ℕ) [NeZero n]
  (hζ : (primitiveRoots n F.Carrier).Nonempty) (k : Type u) [Field k]
  (χ : rootsOfUnity n F.Carrier →* kˣ) (D : Bisector Q.form) (hfair : D.IsFair P)

private local instance : IsAffine (dualGroup Q n k).X.left :=
  isAffine_of_isAffineHom (dualGroup Q n k).X.hom

attribute [local instance] unitsModPowFintype unitsModPowDecidableEq

/-- For `n` odd, the product of the coordinate algebra of Weissman's L-group is the pointwise
product of functions `Fˣ/Fˣⁿ → O(G^∨)`. -/
theorem weissmanLGroupCoordinates_evalFibre_mul_of_not_even (hn : ¬Even n)
    (e : UnitsModPow F.Carrier n) (A B : WeissmanLGroupCoordinates F Q n hζ k χ D hfair) :
    evalFibre _ _ e (A * B) = evalFibre _ _ e A * evalFibre _ _ e B :=
  evalFibre_mul_of_τ_eq_one _ _ (weissmanTwistDatum_τ_eq_one_of_not_even F Q n hζ χ D hfair hn)
    e A B

/-- For `n` odd, the comultiplication of the coordinate algebra of Weissman's L-group is that of
`O(Fˣ/Fˣⁿ) ⊗ O(G^∨)`. -/
theorem weissmanLGroupCoordinates_comul_of_not_even (hn : ¬Even n)
    (A : WeissmanLGroupCoordinates F Q n hζ k χ D hfair) :
    doubleTwistComul _ _ A =
      ∑ e₁ : UnitsModPow F.Carrier n, ∑ e₂ : UnitsModPow F.Carrier n,
        TensorProduct.map (ofFibre (dualCentreCoordinateMap Q n k).hom
            (weissmanTwistDatum F Q n hζ χ D hfair) e₁)
          (ofFibre (dualCentreCoordinateMap Q n k).hom (weissmanTwistDatum F Q n hζ χ D hfair) e₂)
          (Coalgebra.comul (R := k) (evalFibre _ _ (e₁ * e₂) A)) :=
  doubleTwistComul_of_σ_eq_one _ _
    (weissmanTwistDatum_σ_eq_one_of_not_even F Q n hζ χ D hfair hn) A

/-- For `n` odd, the antipode of the coordinate algebra of Weissman's L-group is
`A ↦ (e ↦ S(A(e⁻¹)))`. -/
theorem weissmanLGroupCoordinates_antipode_of_not_even (hn : ¬Even n)
    (e : UnitsModPow F.Carrier n) (A : WeissmanLGroupCoordinates F Q n hζ k χ D hfair) :
    evalFibre _ _ e (doubleTwistAntipode _ _ A) =
      HopfAlgebra.antipode k (evalFibre _ _ e⁻¹ A) :=
  evalFibre_doubleTwistAntipode_of_trivial _ _
    (weissmanTwistDatum_σ_eq_one_of_not_even F Q n hζ χ D hfair hn)
    (weissmanTwistDatum_τ_eq_one_of_not_even F Q n hζ χ D hfair hn) e A

end LGroup

end Langlands.Covering.BrylinskiDeligne
