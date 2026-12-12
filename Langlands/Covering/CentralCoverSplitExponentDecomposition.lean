import Langlands.Covering.CentralCoverPowerSplitting
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicEisensteinPositiveParametersProof
import Langlands.Global.AdelicIntertwiningWeakContinuationReduction

/-!
# Exponents for split component actions on covering functions
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints Multiplicative
open Langlands.KazhdanPatterson (PowerMapOpenAtOne)

universe u v

section Lift

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "P" => fam.P J
local notation "D" => RealCharacterDual F P

include hπ in
/-- In logarithmic coordinates the standard positive split component
has a continuous homomorphic lift through the finite covering. -/
theorem exists_coverPositiveSplitSection :
    ∃ (s₀ : Multiplicative D →ₜ* AdelicGroupPoints F P) (s : Multiplicative D →* E),
      (∀ a, s₀ a ∈ fam.positiveSplitComponent J) ∧
      (∀ a, characterLog F P (s₀ a) = a.toAdd) ∧
      (∀ x ∈ fam.positiveSplitComponent J, s₀ (ofAdd (characterLog F P x)) = x) ∧
      Continuous s ∧ ∀ a, π (s a) = map F P G (fam.p J) (s₀ a) := by
  obtain ⟨s₀, hmem, hinv⟩ := fam.exists_positiveSplitComponent_section J
  let r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩
  have hSurj := (eisensteinPositiveParameters F G P (fam.M J) (fam.A J)
    (fam.p J) (fam.l J) (fam.a J) r).1
  have hlog (a : Multiplicative D) : characterLog F P (s₀ a) = a.toAdd := by
    obtain ⟨x, hx⟩ := hSurj a.toAdd
    change characterLog F P x.val = a.toAdd at hx
    have harg : ofAdd (characterLog F P x.val) = a := by rw [hx, ofAdd_toAdd]
    exact (congrArg (characterLog F P) ((congrArg s₀ harg).symm.trans
      (hinv x.val x.property))).trans hx
  let j := (map F P G (fam.p J)).comp s₀
  have hPow (n : ℕ) (hn : 0 < n) :
      ∃ e : Multiplicative D ≃ₜ Multiplicative D, ∀ a : Multiplicative D, e a = a ^ n := by
    let e : D ≃ₜ D := Homeomorph.smulOfNeZero (n : ℝ) (Nat.cast_ne_zero.mpr hn.ne')
    refine ⟨show Multiplicative D ≃ₜ Multiplicative D from e, fun a => ?_⟩
    apply toAdd.injective
    change (n : ℝ) • a.toAdd = n • a.toAdd
    exact Nat.cast_smul_eq_nsmul ℝ _ _
  obtain ⟨s, ⟨hs, hproj⟩, _⟩ := hπ.existsUnique_lift_of_powers j.toMonoidHom j.continuous
    (fun n hn => by
      obtain ⟨e, he⟩ := hPow n hn
      simpa only [← he] using e.bijective)
    (fun n hn => by
      obtain ⟨e, he⟩ := hPow n hn
      unfold PowerMapOpenAtOne
      rw [← show (e : Multiplicative D → Multiplicative D) = (fun g => g ^ n) from funext he]
      exact (e.map_nhds_eq 1).trans (congrArg nhds ((he 1).trans (one_pow n))))
  exact ⟨s₀, s, hmem, hlog, hinv, hs, hproj⟩

end Lift

section Decomposition

variable {F : Type u} [Field F]
  {P : GroupScheme (Spec (CommRingCat.of F))} {E : Type v} [Group E] [TopologicalSpace E]
  (s : Multiplicative (RealCharacterDual F P) →* E)

/-- An unnormalized exponent for a lifted split action in logarithmic
coordinates has polynomial orbit after removal of its exponential factor. -/
def HasCoverSplitExponent (lam : ComplexCharacterParameter F P) (f : E → ℂ) : Prop :=
  ∃ k : ℕ, ∀ e : E, (fun ℓ : RealCharacterDual F P =>
    f (s (ofAdd ℓ) * e) * Complex.exp (-complexParameterPairing F P lam ℓ)) ∈
      polynomialFunctions (RealCharacterDual F P) k

/-- The polynomial orbit condition with a specified degree bound. -/
def HasCoverSplitExponentOfDegree (lam : ComplexCharacterParameter F P) (k : ℕ) (f : E → ℂ) : Prop :=
  ∀ e : E, (fun ℓ : RealCharacterDual F P =>
    f (s (ofAdd ℓ) * e) * Complex.exp (-complexParameterPairing F P lam ℓ)) ∈
      polynomialFunctions (RealCharacterDual F P) k

omit [TopologicalSpace E] in
/-- Increasing the bound preserves the polynomial orbit condition. -/
theorem HasCoverSplitExponentOfDegree.mono {lam : ComplexCharacterParameter F P} {k d : ℕ} {f : E → ℂ}
    (h : HasCoverSplitExponentOfDegree s lam k f) (hkd : k ≤ d) :
    HasCoverSplitExponentOfDegree s lam d f := fun e => polynomialFunctions_mono hkd (h e)

/-- A continuous function with a finite-dimensional orbit under the
homomorphic lift of the split component is a sum of generalized exponents. -/
def CoverSplitExponentDecompositionStatement [IsTopologicalGroup E] (f : E → ℂ) : Prop :=
  Module.Free ℤ (rationalCharacters P) → Module.Finite ℤ (rationalCharacters P) →
  Continuous s → Continuous f →
  let W := Submodule.span ℂ (Set.range fun a : Multiplicative (RealCharacterDual F P) =>
    fun e : E => f (s a * e))
  FiniteDimensional ℂ W →
    ∃ (S : Finset (ComplexCharacterParameter F P)) (parts : ComplexCharacterParameter F P → E → ℂ),
      f = ∑ lam ∈ S, parts lam ∧
      ∀ lam ∈ S, parts lam ∈ W ∧ HasCoverSplitExponent s lam (parts lam)

set_option maxHeartbeats 1600000 in
theorem coverSplitExponentDecomposition [IsTopologicalGroup E] (f : E → ℂ) :
    CoverSplitExponentDecompositionStatement s f := by
  intro hfree hfin hs hf W hWfin
  classical
  let κ := Module.Free.ChooseBasisIndex ℤ (rationalCharacters P)
  let b : Module.Basis κ ℤ (rationalCharacters P) := Module.Free.chooseBasis ℤ _
  let Hd : (κ → ℝ) →+ RealCharacterDual F P :=
    { toFun := basisCoordinateDual (F := F) b
      map_zero' := by
        apply AddMonoidHom.ext
        intro χ
        change basisCoordinateDual (F := F) b 0 χ = 0
        simp only [basisCoordinateDual_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      map_add' := basisCoordinateDual_add (F := F) b }
  let τ := AddMonoidHom.toMultiplicative Hd
  let T : Multiplicative (κ → ℝ) →* Module.End ℂ (E → ℂ) :=
    { toFun := fun t => leftTranslationEnd (s (τ t))
      map_one' := by rw [map_one, map_one]; ext f e; simp [leftTranslationEnd]
      map_mul' := fun t t' => by
        apply LinearMap.ext
        intro g
        funext e
        change g (s (τ (t * t')) * e) = g (s (τ t') * (s (τ t) * e))
        rw [← mul_assoc, ← map_mul, ← map_mul, mul_comm t' t] }
  have hstable (t) : ∀ g ∈ W, T t g ∈ W := by
    have hle : W ≤ W.comap (T t) := Submodule.span_le.mpr (by
      rintro g ⟨a, rfl⟩
      apply Submodule.subset_span
      refine ⟨a * τ t, funext fun e => ?_⟩
      change f (s (a * τ t) * e) = f (s a * (s (τ t) * e))
      rw [map_mul, mul_assoc])
    exact fun _ hg => hle hg
  have hcontinuous (g : E → ℂ) (hg : g ∈ W) : Continuous g := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨a, rfl⟩ := hg
      exact hf.comp (continuous_const.mul continuous_id)
    | zero => exact continuous_const
    | add f g _ _ hf hg => exact hf.add hg
    | smul c f _ hf => exact hf.const_smul c
  have hcont (g : E → ℂ) (hg : g ∈ W) (e : E) :
      Continuous fun t : κ → ℝ => T (ofAdd t) g e := by
    change Continuous fun t : κ → ℝ => g (s (ofAdd (basisCoordinateDual (F := F) b t)) * e)
    exact (hcontinuous g hg).comp ((hs.comp (continuous_ofAdd.comp
      (continuous_basisCoordinateDual (F := F) b))).mul continuous_const)
  obtain ⟨n, hdec⟩ := exists_exponentPolynomial_decomposition T W hstable hcont
  have hfW : f ∈ W := Submodule.subset_span ⟨1, funext fun e => by
    change f (s 1 * e) = f e
    rw [map_one, one_mul]⟩
  obtain ⟨S, parts, hsum, hparts⟩ := hdec f hfW
  have hinj := basisParameter_injective (F := F) b
  refine ⟨S.image (basisParameter (F := F) b),
    fun lam => parts (Function.invFun (basisParameter (F := F) b) lam), ?_, ?_⟩
  · rw [Finset.sum_image fun x _ y _ h => hinj h]
    exact hsum.trans (Finset.sum_congr rfl fun mu _ => congrArg parts
      (Function.leftInverse_invFun hinj mu).symm)
  · intro lam hlam
    obtain ⟨mu, hmu, rfl⟩ := Finset.mem_image.mp hlam
    simp only [Function.leftInverse_invFun hinj mu]
    obtain ⟨hW, hPolynomial⟩ := hparts mu hmu
    refine ⟨hW, ⟨n, fun e => ?_⟩⟩
    have hEq : (fun ℓ : RealCharacterDual F P => parts mu (s (ofAdd ℓ) * e) *
        Complex.exp (-complexParameterPairing F P (basisParameter (F := F) b mu) ℓ)) =
        (fun t : κ → ℝ => T (ofAdd t) (parts mu) e *
          Complex.exp (-∑ i, (t i : ℂ) * mu i)) ∘ basisCoordinates (F := F) b := by
      funext ℓ
      rw [Function.comp_apply, complexParameterPairing_basisParameter]
      change _ = parts mu (s (ofAdd (basisCoordinateDual (F := F) b (fun j => ℓ (b j)))) * e) *
        Complex.exp (-∑ j, (ℓ (b j) : ℂ) * mu j)
      rw [basisCoordinateDual_eval]
    rw [hEq]
    exact comp_linearMap_mem_polynomialFunctions (basisCoordinates (F := F) b) (hPolynomial e)

end Decomposition

end Langlands.Covering.CentralCover
