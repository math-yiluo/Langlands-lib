import Langlands.Endoscopy.Tempered.GLCycleWhittakerStatement
import Langlands.TraceFormula.PiTwistedOrbitalProduct
import Mathlib.Data.Finset.NoncommProd

/-! # Auxiliary and Whittaker characters for twisted transfer on a finite product

The inverse character convention is that of Kottwitz–Shelstad, *Foundations of twisted
endoscopy*, §2.2 and Lemma 5.1.C, with the classical pairing as in *On splitting
invariants and sign conventions*, §5.4. The product assertions are derived from the
individual transformation laws. See the accompanying page for the precise inputs.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered.DirectProduct

open TraceFormula HarmonicAnalysis

universe b j h g u

section
variable {ι : Type b} {J : ι → Type j} [∀ i, Group (J i)]
    {H : ι → Type h} [∀ i, Group (H i)] {G : ι → Type g} [∀ i, Group (G i)]

/-- The auxiliary kernel on the product, in factor coordinates. -/
def kernelCoordinates (π : ∀ i, J i →* H i) :
    (MonoidHom.piMap π).ker ≃* (∀ i, (π i).ker) where
  toFun z i := ⟨z.val i, congrFun (MonoidHom.mem_ker.mp z.property) i⟩
  invFun z := ⟨fun i => (z i).val, MonoidHom.mem_ker.mpr (funext fun i =>
    MonoidHom.mem_ker.mp (z i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The displacement taking one lift to another by left multiplication. -/
def liftDifference {A : Type j} {B : Type h} [Group A] [Group B] (p : A →* B)
    {y y' : A} (e : p y' = p y) : p.ker :=
  ⟨y' * y⁻¹, MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, e, mul_inv_cancel])⟩

/-- Coordinate in the product unipotent subgroup. -/
def subgroupCoordinate (U : ∀ i, Subgroup (G i)) (i : ι) :
    Subgroup.pi Set.univ U →* U i where
  toFun x := ⟨x.val i, x.property i (Set.mem_univ i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Fintype ι]

/-- External product of characters. -/
def externalCharacter (ω : ∀ i, G i →* ℂˣ) : (∀ i, G i) →* ℂˣ :=
  ∏ i, (ω i).comp (Pi.evalMonoidHom G i)

/-- Character on the kernel of the actual product projection. -/
def auxiliaryProduct (π : ∀ i, J i →* H i) (κ : ∀ i, (π i).ker →* ℂˣ) :
    (MonoidHom.piMap π).ker →* ℂˣ :=
  (externalCharacter κ).comp (kernelCoordinates π).toMonoidHom

/-- Whittaker character on the product subgroup. -/
def whittakerCharacter (U : ∀ i, Subgroup (G i)) (χ : ∀ i, U i →* ℂˣ) :
    Subgroup.pi Set.univ U →* ℂˣ :=
  ∏ i, (χ i).comp (subgroupCoordinate U i)

/-- Pointwise product, allowing the individual values to vanish off the matching locus. -/
def factorProduct (Δ : ∀ i, J i → G i → ℂ) (y : ∀ i, J i) (δ : ∀ i, G i) : ℂ :=
  ∏ i, Δ i (y i) (δ i)

end

/-- The inverse kernel character and the covariant source character. -/
def TransferLaw {J : Type j} {H : Type h} {G : Type g} [Group J] [Group H] [Group G]
    (π : J →* H) (κ : π.ker →* ℂˣ) (θ : G →* G) (ω : G →* ℂˣ) (Δ : J → G → ℂ) : Prop :=
  ∀ (z : π.ker) (y : J) (x δ : G), Δ (z.val * y) (twistedConj θ x δ) =
    (κ z : ℂ)⁻¹ * (ω x : ℂ) * Δ y δ

/-- Nonarchimedean test conditions with compact support modulo the kernel,
expressed using a compact set downstairs. -/
def AuxiliaryTest {J : Type j} {H : Type h} [Group J] [Group H]
    [TopologicalSpace J] [TopologicalSpace H] (π : J →* H) (κ : π.ker →* ℂˣ)
    (f : J → ℂ) : Prop :=
  (∀ (z : π.ker) (y : J), f (z.val * y) = (κ z : ℂ)⁻¹ * f y) ∧
  IsLocallyConstant f ∧ ∃ K : Set H, IsCompact K ∧ ∀ y, f y ≠ 0 → π y ∈ K

/-- Character laws across distinct twisted factors, each of which can itself be a cycle. -/
def CharacterProductStatement : Prop :=
  ∀ {ι : Type b} [Fintype ι] [DecidableEq ι],
    (∀ {J : ι → Type j} [∀ i, Group (J i)] {H : ι → Type h} [∀ i, Group (H i)]
        (π : ∀ i, J i →* H i) (κ : ∀ i, (π i).ker →* ℂˣ),
      (∀ ρ : (MonoidHom.piMap π).ker →* ℂˣ, ρ = auxiliaryProduct π κ ↔
        ∀ i z, ρ ((kernelCoordinates π).symm (Pi.mulSingle i z)) = κ i z) ∧
      (∀ [∀ i, TopologicalSpace (J i)] [∀ i, TopologicalSpace (H i)],
        ((∀ i, Continuous (κ i)) → Continuous (auxiliaryProduct π κ)) ∧
        ∀ (f : ∀ i, J i → ℂ), (∀ i, AuxiliaryTest (π i) (κ i) (f i)) →
          AuxiliaryTest (MonoidHom.piMap π) (auxiliaryProduct π κ) (fun y => ∏ i, f i (y i))) ∧
      ∀ {G : ι → Type g} [∀ i, Group (G i)] (θ : ∀ i, G i →* G i)
        (Δ : ∀ i, J i → G i → ℂ),
        (∀ (ω : ∀ i, G i →* ℂˣ), (∀ i, TransferLaw (π i) (κ i) (θ i) (ω i) (Δ i)) →
          TransferLaw (MonoidHom.piMap π) (auxiliaryProduct π κ) (piTwist θ)
            (externalCharacter ω) (factorProduct Δ)) ∧
        ((∀ i, TransferLaw (π i) (κ i) (θ i) 1 (Δ i)) →
          ∀ (y y' : ∀ i, J i) (e : MonoidHom.piMap π y' = MonoidHom.piMap π y) (x δ : ∀ i, G i),
            factorProduct Δ y' (twistedConj (piTwist θ) x δ) =
              (auxiliaryProduct π κ (liftDifference (MonoidHom.piMap π) e) : ℂ)⁻¹ *
                factorProduct Δ y δ)) ∧
    ∀ {G : ι → Type g} [∀ i, Group (G i)] (U : ∀ i, Subgroup (G i)) (χ : ∀ i, U i →* ℂˣ),
      (∀ θ : ∀ i, G i →* G i, (∀ i, PreservesCharacter (θ i) (U i) (χ i)) →
        PreservesCharacter (piTwist θ) (Subgroup.pi Set.univ U) (whittakerCharacter U χ)) ∧
      ∀ {F : Type u} [Field F] [TopologicalSpace F] (ψ : UnitaryAdditiveCharacter F)
        (s : ∀ i, U i →* Multiplicative F),
        (∀ i v, (χ i v : ℂ) = ψ.complex (s i v).toAdd) →
        ∀ v, (whittakerCharacter U χ v : ℂ) =
          ψ.complex (∑ i, (s i (subgroupCoordinate U i v)).toAdd)

end Langlands.Endoscopy.Tempered.DirectProduct
