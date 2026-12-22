import Langlands.Endoscopy.Rigid.LevelCocycles
import Langlands.GaloisCohomology.Field.CartierDual
import Langlands.Cohomology.Profinite.Cup.Pairing

/-! # Characters, the Cartier dual, and the cup product with `H⁰` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open CategoryTheory ProfiniteCohomology GaloisCohomology

universe u

section Dual

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {A : Type u} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A]

instance finite_mulRep {G : Type u} [Group G] {B : Type u} [CommGroup B]
    [MulDistribMulAction G B] [Finite B] : Finite (mulRep (G := G) B) :=
  inferInstanceAs (Finite (Additive B))

/-- The character `A → Kˣ` of an element of the Cartier dual of `mulRep A`. -/
def dualCharacter (φ : cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) : A →* Kˣ where
  toFun a := Additive.toMul (α := Kˣ) (φ (Additive.ofMul (α := A) a))
  map_one' := by
    change Additive.toMul (α := Kˣ) (φ 0) = 1
    rw [map_zero]
    rfl
  map_mul' a b := by
    change Additive.toMul (α := Kˣ) (φ (Additive.ofMul (α := A) a + Additive.ofMul (α := A) b)) = _
    rw [map_add]
    rfl

theorem dualCharacter_apply (φ : cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) (a : A) :
    dualCharacter φ a = Additive.toMul (α := Kˣ) (φ (Additive.ofMul (α := A) a)) :=
  rfl

/-- The character of a Galois-invariant element of the Cartier dual is equivariant. -/
theorem dualCharacter_smul {φ : cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)}
    (hφ : φ ∈ (cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)).ρ.invariants)
    (σ : K ≃ₐ[F] K) (a : A) : dualCharacter φ (σ • a) = σ • dualCharacter φ a := by
  have h : φ (Additive.ofMul (α := A) (σ • a)) = Additive.ofMul (α := Kˣ)
      (σ • Additive.toMul (α := Kˣ) (φ (Additive.ofMul (α := A) (σ⁻¹ • σ • a)))) :=
    (congrArg (fun ψ : cartierDual F K (mulRep (G := K ≃ₐ[F] K) A) =>
      ψ (Additive.ofMul (α := A) (σ • a))) (hφ σ)).symm
  rw [inv_smul_smul] at h
  rw [dualCharacter_apply, h]
  rfl

/-- The element of the Cartier dual of `mulRep A` given by a character `A → Kˣ`. -/
def characterDual (χ : A →* Kˣ) : cartierDual F K (mulRep (G := K ≃ₐ[F] K) A) :=
  (uliftIntLinearEquivAddHom (mulRep (G := K ≃ₐ[F] K) A) (unitsModule F K)).symm
    (MonoidHom.toAdditive χ : Additive A →+ Additive Kˣ)

theorem dualCharacter_characterDual (χ : A →* Kˣ) :
    dualCharacter (characterDual (F := F) χ) = χ :=
  rfl

theorem characterDual_mem_invariants {χ : A →* Kˣ}
    (hχ : ∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = σ • χ a) :
    characterDual (F := F) χ ∈ (cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)).ρ.invariants := by
  intro σ
  apply LinearMap.ext
  intro m
  rw [cartierDual_ρ_apply]
  change Additive.ofMul (α := Kˣ) (σ • χ (σ⁻¹ • Additive.toMul (α := A) m)) =
    Additive.ofMul (α := Kˣ) (χ (Additive.toMul (α := A) m))
  rw [← hχ, smul_inv_smul]

end Dual

section Cup

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [Algebra.IsIntegral F K]
  {A : Type u} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A] [Finite A]
  [IsSmoothRep (mulRep (G := K ≃ₐ[F] K) A)]

instance isSmoothRep_cartierDual_mulRep :
    IsSmoothRep (cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) :=
  isSmoothRep_cartierDual _

/-- The cup product, through the Cartier pairing, of the class of a multiplicative `2`-cocycle
`c` with a class `y` of `H⁰(Γ, Hom(A, Kˣ))` is the class of the push-forward of `c` along the
character of `y`. -/
theorem cupPairing_cohomologyπ_cocycleOfFun {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A}
    (hc : IsTwoCocycle c) (y : cohomology (cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) 0) :
    cupPairing (cartierPairing F K (mulRep (G := K ≃ₐ[F] K) A)) (show 2 + 0 = 2 from rfl)
        (cohomologyπ _ 2 (cocycleOfFun c hc)) y =
      cohomologyπ (unitsModule F K) 2
        (cocycleOfFun (A := Kˣ) (fun σ τ => dualCharacter ((zeroIso _).hom.hom y : _).1 (c σ τ))
          (hc.map _ (dualCharacter_smul ((zeroIso _).hom.hom y).2))) := by
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective _ 0 y
  rw [cupPairing_cohomologyπ]
  refine congrArg (cohomologyπ (unitsModule F K) 2) ?_
  apply cocycles_ext
  refine Eq.trans ?_ (cochainOf_cocycleOfFun (A := Kˣ) _ _).symm
  funext s
  rw [cochainOf_cocycleι_cyclesMap_cupCocycles, cochainOf_cocycleOfFun]
  set φ := ((zeroIso _).hom.hom (cohomologyπ _ 0 z) :
    (cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)).ρ.invariants) with hφ
  have hz : ∀ t : Fin 0 → (K ≃ₐ[F] K),
      cochainOf _ (cocycleι _ 0 z) t = (φ : cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) := by
    intro t
    rw [Subsingleton.elim t Fin.elim0, hφ, zeroIso_hom_cohomology_class_zero]
  rw [hz, φ.2, cartierPairing_tmul]
  rfl

/-- `cupPairing_cohomologyπ_cocycleOfFun` for a class `y` with a prescribed invariant
element. -/
theorem cupPairing_cohomologyπ_cocycleOfFun_of_eq {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A}
    (hc : IsTwoCocycle c) {φ : cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)}
    (hφ : φ ∈ (cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)).ρ.invariants)
    (y : cohomology (cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) 0)
    (hy : (((zeroIso _).hom.hom y : _) : cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) = φ) :
    cupPairing (cartierPairing F K (mulRep (G := K ≃ₐ[F] K) A)) (show 2 + 0 = 2 from rfl)
        (cohomologyπ _ 2 (cocycleOfFun c hc)) y =
      cohomologyπ (unitsModule F K) 2
        (cocycleOfFun (A := Kˣ) (fun σ τ => dualCharacter φ (c σ τ))
          (hc.map _ (dualCharacter_smul hφ))) := by
  subst hy
  exact cupPairing_cohomologyπ_cocycleOfFun hc y

/-- The class in `H⁰(Γ, Hom(A, Kˣ))` of a Galois-equivariant character `χ : A →* Kˣ`. -/
def characterClass (χ : A →* Kˣ) (hχ : ∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = σ • χ a) :
    cohomology (cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) 0 :=
  (zeroIso _).inv.hom ⟨characterDual (F := F) χ, characterDual_mem_invariants hχ⟩

theorem zeroIso_hom_characterClass (χ : A →* Kˣ)
    (hχ : ∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = σ • χ a) :
    (((zeroIso _).hom.hom (characterClass χ hχ) : _) :
      cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) = characterDual (F := F) χ :=
  congrArg Subtype.val ((zeroIso _).inv_hom_id_apply _)

/-- The cup product of the class of `c` with the class of an equivariant character `χ` is the
class of `χ ∘ c`. -/
theorem cupPairing_cohomologyπ_cocycleOfFun_characterClass {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A}
    (hc : IsTwoCocycle c) (χ : A →* Kˣ)
    (hχ : ∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = σ • χ a) :
    cupPairing (cartierPairing F K (mulRep (G := K ≃ₐ[F] K) A)) (show 2 + 0 = 2 from rfl)
        (cohomologyπ _ 2 (cocycleOfFun c hc)) (characterClass χ hχ) =
      cohomologyπ (unitsModule F K) 2
        (cocycleOfFun (A := Kˣ) (fun σ τ => χ (c σ τ)) (hc.map χ hχ)) :=
  cupPairing_cohomologyπ_cocycleOfFun_of_eq hc (characterDual_mem_invariants hχ) _
    (zeroIso_hom_characterClass χ hχ)

end Cup

end Langlands.Endoscopy.Rigid
