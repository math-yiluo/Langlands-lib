import Langlands.AbelianScheme.ComplexProjectiveRatios
import Langlands.GroupScheme.RationalMonoidClosure
import Langlands.GroupScheme.FiniteTypeIdentityComponent
import Langlands.GroupScheme.Absolute.FiniteIndexQuotientProperProof
import Langlands.CategoryTheory.GroupObjectDescent

/-! # Zariski closures of continuous one-parameter families of complex points

Let `X` be an abelian scheme over `Spec ℂ` and `ψ : ℂᵈ → X(ℂ)` a continuous additive map. The
Zariski closure of the image of `ψ` is a smooth closed subgroup of `X`; its identity component
is an abelian scheme `H` with a closed immersion `J : H ⟶ X`. Because `ℂᵈ` is connected, every
point `ψ x` already lies on `H`. Also recorded: a homomorphism of abelian schemes over `ℂ`
that is surjective on complex points is surjective. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Langlands.AbelianScheme.complexPointTopology

namespace Langlands.AbelianScheme

namespace ComplexPointClosure

open Langlands.GroupScheme

/-- The point of the underlying scheme at which a complex point is located. -/
abbrev location {X : AbelianScheme ComplexBase} (p : ComplexPoints X) : X.X.left :=
  p.toMul.left (IsLocalRing.closedPoint ℂ)

theorem location_complexPointMap {Y X : AbelianScheme ComplexBase} (J : Y ⟶ X)
    (p : ComplexPoints Y) : location (complexPointMap J p) = hom J (location p) :=
  rfl

/-- A complex point located on the image of a closed immersion of abelian schemes is the
image of a complex point. -/
theorem exists_complexPointMap_eq {Y X : AbelianScheme ComplexBase} (J : Y ⟶ X)
    [IsClosedImmersion (hom J)] (q : ComplexPoints X) (hq : location q ∈ Set.range (hom J)) :
    ∃ p, complexPointMap J p = q := by
  have hsub : Set.range q.toMul.left ⊆ Set.range (hom J) := by
    rintro _ ⟨y, rfl⟩
    have hy : y = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) y _
    rw [hy]
    exact hq
  have : IsReduced (Over.mk (𝟙 ComplexBase)).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of ℂ)))
  obtain ⟨l, hl⟩ := FiniteIndexTransfer.exists_lift_of_range_subset (hom J) q.toMul.left hsub
  have hw : l ≫ Y.X.hom = (Over.mk (𝟙 ComplexBase)).hom := by
    rw [← Over.w (groupHom J).hom.hom, ← Category.assoc]
    change (l ≫ hom J) ≫ X.X.hom = _
    rw [hl]
    exact Over.w q.toMul
  refine ⟨Additive.ofMul (Over.homMk l hw), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact hl

/-- **Zariski closure of a uniformized subgroup.** For a continuous additive map
`ψ : ℂᵈ → X(ℂ)`, there is an abelian scheme `H` with a closed immersion `J : H ⟶ X` such that
every `ψ x` is the image of a complex point of `H`, and every complex point of `H` is located
in the Zariski closure of the locations of the points `ψ x`. -/
theorem exists_closure {X : AbelianScheme ComplexBase} {d : ℕ}
    (ψ : (Fin d → ℂ) →+ ComplexPoints X) (hψ : Continuous ψ) :
    ∃ (H : AbelianScheme ComplexBase) (J : H ⟶ X), IsClosedImmersion (hom J) ∧
      (∀ x, ∃ p, complexPointMap J p = ψ x) ∧
      ∀ p : ComplexPoints H,
        location (complexPointMap J p) ∈ closure (location '' Set.range ψ) := by
  let M : Submonoid (rationalPoints X.toGrp) :=
    { carrier := {a | ∃ x, ψ x = Additive.ofMul a}
      one_mem' := ⟨0, map_zero ψ⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, by rw [map_add, hx, hy]; rfl⟩ }
  obtain ⟨G, j, hj, hsm, hrange⟩ := exists_rationalMonoidClosure (k := ℂ) X.toGrp M
  have : IsClosedImmersion j.hom.hom.left := hj
  have himage : rationalPointImage X.toGrp (M : Set _) = location '' Set.range ψ := by
    ext z
    constructor
    · rintro ⟨a, ⟨x, hx⟩, rfl⟩
      exact ⟨ψ x, ⟨x, rfl⟩, by rw [hx]; rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨(ψ x).toMul, ⟨x, rfl⟩, rfl⟩
  rw [himage] at hrange
  let ι₀ := finiteTypeIdentityComponentι G
  let J₀ : finiteTypeIdentityComponent G ⟶ X.toGrp := ι₀ ≫ j
  have hJ₀ : IsClosedImmersion J₀.hom.hom.left := by
    change IsClosedImmersion (ι₀.hom.hom.left ≫ j.hom.hom.left)
    infer_instance
  have : Mono J₀.hom.hom := Over.mono_of_mono_left _
  let H : AbelianScheme ComplexBase :=
    { toGrp := finiteTypeIdentityComponent G
      comm := CategoryTheory.GroupObjectDescent.commMonObjOfMono J₀.hom.hom
      smooth := by
        change Smooth (finiteTypeIdentityComponent G).X.hom
        rw [← Over.w ι₀.hom.hom]
        infer_instance
      proper := by
        change IsProper (finiteTypeIdentityComponent G).X.hom
        rw [← Over.w J₀.hom.hom]
        infer_instance
      geometricallyConnected := by
        change GeometricallyConnected (finiteTypeIdentityComponent G).X.hom
        infer_instance }
  let J : H ⟶ X := Additive.ofMul J₀
  have hJ : IsClosedImmersion (hom J) := hJ₀
  have hrangeJ : Set.range (hom J) = j.hom.hom.left '' IdentityComponent.identitySet G := by
    change Set.range (ι₀.hom.hom.left ≫ j.hom.hom.left) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      IdentityComponent.FiniteType.range_finiteTypeIdentityComponentι]
  refine ⟨H, J, hJ, ?_, ?_⟩
  · -- every `ψ x` lies on the identity component, by connectedness of `ℂᵈ`
    have hloc : ∀ x, location (ψ x) ∈ Set.range j.hom.hom.left := fun x => by
      rw [hrange]
      exact subset_closure ⟨ψ x, ⟨x, rfl⟩, rfl⟩
    have hI := IdentityComponent.FiniteType.isClopen_identitySet G
    let Z₀ := j.hom.hom.left '' IdentityComponent.identitySet G
    let Z₁ := j.hom.hom.left '' (IdentityComponent.identitySet G)ᶜ
    have hZ₀ : IsClosed Z₀ := j.hom.hom.left.isClosedEmbedding.isClosedMap _ hI.isClosed
    have hZ₁ : IsClosed Z₁ :=
      j.hom.hom.left.isClosedEmbedding.isClosedMap _ hI.isOpen.isClosed_compl
    let S₀ := ψ ⁻¹' {p | location p ∈ Z₀}
    have hS₀ : IsClosed S₀ := (ComplexProjectiveRatios.isClosed_pointLocus hZ₀).preimage hψ
    have hS₁ : IsClosed (ψ ⁻¹' {p | location p ∈ Z₁}) :=
      (ComplexProjectiveRatios.isClosed_pointLocus hZ₁).preimage hψ
    have hcompl : S₀ᶜ = ψ ⁻¹' {p | location p ∈ Z₁} := by
      ext x
      obtain ⟨h, hh⟩ := hloc x
      simp only [S₀, Z₀, Z₁, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [← hh, (j.hom.hom.left.isClosedEmbedding.injective).mem_set_image,
        (j.hom.hom.left.isClosedEmbedding.injective).mem_set_image]
      rfl
    have hclopen : IsClopen S₀ := ⟨hS₀, by rw [← isClosed_compl_iff, hcompl]; exact hS₁⟩
    have h0 : (0 : Fin d → ℂ) ∈ S₀ := by
      show location (ψ 0) ∈ j.hom.hom.left '' IdentityComponent.identitySet G
      rw [← hrangeJ, map_zero]
      have h1 : complexPointMap J 0 = 0 := map_zero _
      rw [← h1, location_complexPointMap]
      exact ⟨_, rfl⟩
    have huniv := hclopen.eq_univ ⟨0, h0⟩
    intro x
    have hx : x ∈ S₀ := huniv ▸ Set.mem_univ x
    apply exists_complexPointMap_eq J
    rw [hrangeJ]
    exact hx
  · intro p
    rw [location_complexPointMap, ← hrange]
    change j.hom.hom.left (ι₀.hom.hom.left (location p)) ∈ _
    exact ⟨_, rfl⟩

/-- A homomorphism of abelian schemes over `ℂ` that is surjective on complex points is
surjective: its image is closed by properness and contains every closed point. -/
theorem surjective_of_complexPointMap {Y X : AbelianScheme ComplexBase} (π : Y ⟶ X)
    (hπ : Function.Surjective (complexPointMap π)) : Surjective (hom π) := by
  have : JacobsonSpace X.X.left := LocallyOfFiniteType.jacobsonSpace X.X.hom
  have : UniversallyClosed (hom π ≫ X.X.hom) := by
    change UniversallyClosed ((groupHom π).hom.hom.left ≫ X.X.hom)
    rw [Over.w]
    infer_instance
  have : UniversallyClosed (hom π) := UniversallyClosed.of_comp_of_isSeparated _ X.X.hom
  have hcl : IsClosed (Set.range (hom π)) := (hom π).isClosedMap.isClosed_range
  have hpts : closedPoints X.X.left ⊆ Set.range (hom π) := by
    intro z hz
    let w : ComplexPoints X := Additive.ofMul
      (Over.homMk (pointOfClosedPoint X.X.hom z hz) (pointOfClosedPoint_comp X.X.hom z hz))
    obtain ⟨v, hv⟩ := hπ w
    refine ⟨location v, ?_⟩
    rw [← location_complexPointMap, hv]
    exact pointOfClosedPoint_apply X.X.hom z hz _
  refine ⟨fun y => ?_⟩
  have h := closure_minimal hpts hcl
  rw [closure_closedPoints] at h
  exact h (Set.mem_univ y)

end ComplexPointClosure

end Langlands.AbelianScheme
