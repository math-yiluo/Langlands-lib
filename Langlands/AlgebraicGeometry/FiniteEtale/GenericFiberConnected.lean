import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.DenseOpenNormal
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.GaloisAction

/-!
# The generic fibre of a connected finite étale cover of a normal scheme

Let `Y` be an irreducible locally noetherian scheme whose local rings are integrally closed
domains, and `P` a connected finite étale `Y`-scheme.

* `isConnected_pullback_of_genericPoint_mem_range`: for a preimmersion `η : T ⟶ Y` from a
  connected scheme whose image contains the generic point of `Y` (for instance the generic point
  `Spec K(Y) → Y`), the base change `P ×_Y T` is connected.
* `exists_galoisToAut_eq`: for a morphism `η : Spec K ⟶ Y` from a field such that `P ×_Y Spec K`
  is connected and a separable closure `Ω` of `K`, the Galois group `Gal(Ω/K)` acts transitively,
  by precomposition with `Spec σ`, on the geometric fibre of `P` at `Spec Ω → Spec K → Y`.

The first statement is the geometric input of SGA 1, Exposé V, Proposition 8.2: the scheme `P` is
normal, hence irreducible, and its generic fibre is homeomorphic to the set of points of `P` over
the generic point of `Y`, which contains the generic point of `P` and lies in its closure.
-/

noncomputable section

universe u

open CategoryTheory Limits PreGaloisCategory

namespace AlgebraicGeometry.Scheme.FiniteEtale

/-- **The generic fibre of a connected finite étale cover of a normal scheme is connected.** Let
`Y` be an irreducible locally noetherian scheme whose local rings are integrally closed domains,
`P` a connected finite étale `Y`-scheme and `η : T ⟶ Y` a preimmersion from a connected scheme
whose image contains the generic point of `Y`. Then the base change `P ×_Y T` is a connected
finite étale `T`-scheme. -/
theorem isConnected_pullback_of_genericPoint_mem_range {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IrreducibleSpace Y]
    (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y))
    {T : Scheme.{u}} [ConnectedSpace T] (η : T ⟶ Y) [IsPreimmersion η]
    (hη : genericPoint Y ∈ Set.range η) (P : Y.FiniteEtale) [IsConnected P] :
    IsConnected ((pullback η).obj P) := by
  have : ConnectedSpace Y := inferInstance
  have := connectedSpace_of_isConnected (Y := Y) P
  have : Etale P.obj.hom := P.obj.prop
  have : IsFinite P.obj.hom := P.property
  have : IsLocallyNoetherian P.obj.left :=
    LocallyOfFiniteType.isLocallyNoetherian (Y := Y) P.obj.hom
  have : IrreducibleSpace P.obj.left := irreducibleSpace_of_isDomain_stalk P.obj.left fun x ↦
    (Scheme.isDomain_and_isIntegrallyClosed_stalk_of_etale_of_isDomain P.obj.hom hY x).1
  have hf : Function.Surjective P.obj.hom := by
    obtain ⟨x⟩ := (inferInstance : Nonempty P.obj.left)
    have hc : IsClopen (Set.range P.obj.hom : Set Y) :=
      ⟨P.obj.hom.isClosedMap.isClosed_range, P.obj.hom.isOpenMap.isOpen_range⟩
    exact Set.range_eq_univ.1 (IsClopen.eq_univ (α := Y) hc ⟨_, x, rfl⟩)
  have hgen : P.obj.hom (genericPoint P.obj.left) = genericPoint Y := by
    have h := (genericPoint_spec P.obj.left).image P.obj.hom.continuous
    rw [Set.image_univ, hf.range_eq, closure_univ] at h
    exact h.eq (genericPoint_spec Y)
  let g : ((pullback η).obj P).obj.left ⟶ P.obj.left := Limits.pullback.fst P.obj.hom η
  have : IsPreimmersion g := inferInstanceAs (IsPreimmersion (Limits.pullback.fst P.obj.hom η))
  have hmem : genericPoint P.obj.left ∈ Set.range g := by
    change _ ∈ Set.range (Limits.pullback.fst P.obj.hom η)
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, hgen]
    exact hη
  have hirr : IsIrreducible (Set.range g) :=
    ⟨⟨_, hmem⟩, fun u v hu hv ⟨p, _, hpu⟩ ⟨q, _, hqv⟩ ↦
      ⟨_, hmem, (genericPoint_specializes p).mem_open hu hpu,
        (genericPoint_specializes q).mem_open hv hqv⟩⟩
  have : IrreducibleSpace (Set.range g) := Subtype.irreducibleSpace hirr
  have : IrreducibleSpace ((pullback η).obj P).obj.left :=
    Function.Surjective.irreducibleSpace (g.isEmbedding.toHomeomorph).symm.continuous
      (g.isEmbedding.toHomeomorph).symm.surjective
  exact isConnected_of_connectedSpace _

section Galois

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [IsSepClosed Ω]

/-- **`Gal(Ω/K)` acts transitively on the `Ω`-points of a connected finite étale `K`-scheme.**
For a separable closure `Ω` of `K` and a connected finite étale `K`-scheme `Q`, any two
`K`-morphisms `Spec Ω → Q` differ by precomposition with `Spec σ` for some `σ ∈ Gal(Ω/K)`. -/
lemma exists_galoisOverHom_comp_eq (Q : (Spec (.of K)).FiniteEtale) [IsConnected Q]
    (y₁ y₂ : (pointSmallEtale (specAlgebraMap K Ω)).fiber.obj Q.obj) :
    ∃ σ : Gal(Ω/K), galoisOverHom σ ≫ y₁ = y₂ := by
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq Gal(Ω/K)
    (Langlands.Henniart.Laumon.fieldFiberLift K Ω y₁)
    (Langlands.Henniart.Laumon.fieldFiberLift K Ω y₂)
  refine ⟨σ, Langlands.Henniart.Laumon.fieldFiberLift_injective K Ω Q ?_⟩
  rw [← Langlands.Henniart.Laumon.fieldGaloisToAut_fieldFiberLift]
  exact hσ

/-- **Transitivity of the Galois action on a geometric fibre.** Let `η : Spec K ⟶ Y` be a
morphism from the spectrum of a field, `Ω` a separable closure of `K` and `P` a finite étale
`Y`-scheme whose base change `P ×_Y Spec K` is connected. Then `Gal(Ω/K)`, acting by
precomposition with `Spec σ` (`galoisToAut`), acts transitively on the geometric fibre of `P`
at `Spec Ω → Spec K → Y`. -/
theorem exists_galoisToAut_eq {Y : Scheme.{u}} (η : Spec (.of K) ⟶ Y) (P : Y.FiniteEtale)
    [IsConnected ((pullback η).obj P)] (x y : (fiber (pointOfAlgebra Ω η)).obj P) :
    ∃ σ : Gal(Ω/K), (galoisToAut η σ).asIso.hom.app P x = y := by
  let τ := pullbackFiberIso η (specAlgebraMap K Ω)
  obtain ⟨x', rfl⟩ : ∃ x', τ.hom.app P x' = x :=
    ⟨τ.inv.app P x, ConcreteCategory.congr_hom (τ.inv_hom_id_app P) x⟩
  obtain ⟨y', rfl⟩ : ∃ y', τ.hom.app P y' = y :=
    ⟨τ.inv.app P y, ConcreteCategory.congr_hom (τ.inv_hom_id_app P) y⟩
  obtain ⟨σ, hσ⟩ := exists_galoisOverHom_comp_eq (Ω := Ω) ((pullback η).obj P) x' y'
  refine ⟨σ, fiber_ext _ ?_⟩
  refine (galoisToAut_hom_app_left η σ P (τ.hom.app P x')).trans ?_
  rw [pullbackFiberIso_hom_app_left, pullbackFiberIso_hom_app_left, ← hσ]
  rfl

end Galois

end AlgebraicGeometry.Scheme.FiniteEtale
