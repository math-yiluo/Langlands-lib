import Langlands.LocalField.FiniteGaloisCocyclesStatement
import Langlands.LocalField.FiniteSubextensionsBoundedDegreeProof
import Mathlib.GroupTheory.SemidirectProduct

/-! # Bounded descent and finiteness of nonabelian Galois cocycles

The action and the cocycle form a single homomorphism to the semidirect product
of the coefficient group by its automorphism group. The kernel cuts out a finite
Galois extension whose degree is the order of the image.
-/

namespace Langlands.LocalField

universe u v w

open scoped Topology

/-- A homomorphism with open kernel descends to a Galois extension of degree
exactly the order of its image. -/
theorem galoisFactorOfOpenKernel {F : Type u} [Field F] {K : Type v} [Field K]
    [Algebra F K] [IsGalois F K] {G : Type w} [Group G] (f : Gal(K/F) →* G)
    (ho : IsOpen (f.ker : Set Gal(K/F))) :
    ∃ E : FiniteGaloisIntermediateField F K,
      Module.finrank F E = Nat.card f.range ∧ E.fixingSubgroup = f.ker ∧
      ∃ g : Gal(E/F) →* G, ∀ σ : Gal(K/F), g (σ.restrictNormal E) = f σ := by
  let L := IntermediateField.fixedField f.ker
  have hL : L.fixingSubgroup = f.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨f.ker, f.ker.isClosed_of_isOpen ho⟩
  have : FiniteDimensional F L := (InfiniteGalois.isOpen_iff_finite L).mp (by
    rw [hL]
    exact ho)
  have : IsGalois F L := (InfiniteGalois.normal_iff_isGalois L).mp (by
    rw [hL]
    infer_instance)
  refine ⟨⟨L⟩, ?_, hL, ?_⟩
  · change Module.finrank F L = _
    rw [IntermediateField.finrank_eq_fixingSubgroup_index K, hL, Subgroup.index_ker]
  · let r : Gal(K/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L
    have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective K
    have hker : r.ker ≤ f.ker := (L.restrictNormalHom_ker.trans hL).le
    refine ⟨r.liftOfSurjective hr ⟨f, hker⟩, fun σ => ?_⟩
    exact r.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hr) ⟨f, hker⟩ σ

/-- Bounded descent of the action and cocycle through the very same restriction map. -/
theorem galoisCocycleBound : GaloisCocycleBoundStatement.{u,v,w} := by
  intro F _ K _ _ _ W _ _ a ha c hc ht
  obtain ⟨A, hA, hfixA⟩ := ha
  obtain ⟨C, hC, hfixC⟩ := ht
  let f : Gal(K/F) →* SemidirectProduct W (MulAut W) (MonoidHom.id _) :=
    { toFun := fun σ => ⟨c σ, a σ⟩
      map_one' := SemidirectProduct.ext (hfixC 1 C.fixingSubgroup.one_mem) (map_one a)
      map_mul' := fun σ τ => SemidirectProduct.ext (hc σ τ) (map_mul a σ τ) }
  have hmem (σ : Gal(K/F)) : σ ∈ f.ker ↔ c σ = 1 ∧ a σ = 1 := by
    change f σ = 1 ↔ _
    exact ⟨fun h => ⟨congrArg SemidirectProduct.left h, congrArg SemidirectProduct.right h⟩,
      fun h => SemidirectProduct.ext h.1 h.2⟩
  have ho : IsOpen (f.ker : Set Gal(K/F)) := by
    apply f.ker.isOpen_of_mem_nhds (g := 1)
    apply Filter.mem_of_superset ((A.fixingSubgroup_isOpen.inter C.fixingSubgroup_isOpen).mem_nhds
      ⟨A.fixingSubgroup.one_mem, C.fixingSubgroup.one_mem⟩)
    exact fun σ h => (hmem σ).mpr ⟨hfixC σ h.2, hfixA σ h.1⟩
  obtain ⟨E, hdegree, hker, g, hg⟩ := galoisFactorOfOpenKernel f ho
  refine ⟨E, ?_, fun σ => by rw [hker, hmem], SemidirectProduct.rightHom.comp g,
    fun σ => (g σ).left, ?_, ?_⟩
  · rw [hdegree, ← SemidirectProduct.card (φ := MonoidHom.id (MulAut W))]
    have : Finite (SemidirectProduct W (MulAut W) (MonoidHom.id _)) :=
      Finite.of_equiv (W × MulAut W) SemidirectProduct.equivProd.symm
    exact Nat.card_le_card_of_injective _ f.range.subtype_injective
  · intro σ τ
    exact congrArg SemidirectProduct.left (map_mul g σ τ)
  · intro σ
    exact ⟨congrArg SemidirectProduct.right (hg σ), congrArg SemidirectProduct.left (hg σ)⟩

/-- The bounded-degree theorem for bundled finite Galois subfields of any
algebraic closure, including a closure in a different universe. -/
theorem finiteGaloisFieldsOfBoundedDegree (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    (K : Type v) [Field K] [Algebra F K] [IsAlgClosure F K] (n : ℕ) :
    {E : FiniteGaloisIntermediateField F K | Module.finrank F E ≤ n}.Finite := by
  let i := (IsAlgClosure.equiv F K (AlgebraicClosure F)).toAlgHom
  let j : FiniteGaloisIntermediateField F K → IntermediateField F (AlgebraicClosure F) :=
    fun E => E.toIntermediateField.map i
  have hj : Function.Injective j :=
    (IntermediateField.map_injective i).comp FiniteGaloisIntermediateField.val_injective
  refine Set.Finite.of_finite_image (f := j) ((finiteSubextensionsBoundedDegree F n).subset ?_)
    hj.injOn
  rintro _ ⟨E, hE, rfl⟩
  let e := (E.toIntermediateField.equivMap i).toLinearEquiv
  exact ⟨e.finiteDimensional, e.finrank_eq.ge.trans hE⟩

/-- Finiteness of the set of actual cocycles, with triviality on a finite
intermediate field's fixing subgroup as the continuity condition. -/
theorem finiteGaloisCocycles : FiniteFixingGaloisCocyclesStatement.{u,v,w} := by
  intro F _ _ _ _ _ K _ _ _ W _ _ a ha
  let maps (E : FiniteGaloisIntermediateField F K) : Set (Gal(K/F) → W) :=
    Set.range (fun d : Gal(E/F) → W => fun σ : Gal(K/F) => d (σ.restrictNormal E))
  have hfin (E : FiniteGaloisIntermediateField F K) : (maps E).Finite := Set.finite_range _
  have hfields := finiteGaloisFieldsOfBoundedDegree F K (Nat.card W * Nat.card (MulAut W))
  apply (hfields.biUnion (fun E _ => hfin E)).subset
  rintro c ⟨hc, ht⟩
  obtain ⟨E, hE, _, _, d, _, hd⟩ := galoisCocycleBound F K W a ha c hc ht
  exact Set.mem_biUnion hE ⟨d, funext fun σ => (hd σ).2⟩

/-- With the coefficient group fixed, one open normal subgroup works simultaneously
for every action and cocycle satisfying the finite fixing conditions. -/
theorem exists_common_galois_cocycle_field (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    (K : Type v) [Field K] [Algebra F K] [IsAlgClosure F K]
    (W : Type w) [Group W] [Finite W] :
    ∃ L : FiniteGaloisIntermediateField F K, ∀ (a : Gal(K/F) →* MulAut W),
      (∃ A : IntermediateField F K, FiniteDimensional F A ∧ ∀ σ ∈ A.fixingSubgroup, a σ = 1) →
      ∀ c : Gal(K/F) → W, (∀ σ τ, c (σ * τ) = c σ * a σ (c τ)) →
      (∃ C : IntermediateField F K, FiniteDimensional F C ∧ ∀ σ ∈ C.fixingSubgroup, c σ = 1) →
      ∀ σ ∈ L.fixingSubgroup, c σ = 1 ∧ a σ = 1 := by
  obtain ⟨L, hL⟩ := (finiteGaloisFieldsOfBoundedDegree F K
    (Nat.card W * Nat.card (MulAut W))).bddAbove
  refine ⟨L, ?_⟩
  intro a ha c hc ht σ hσ
  obtain ⟨E, hE, hker, _⟩ := galoisCocycleBound F K W a ha c hc ht
  have hle : E.toIntermediateField ≤ L.toIntermediateField := hL hE
  exact (hker σ).mp (IntermediateField.fixingSubgroup_le hle hσ)

section Continuity

variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
  {W : Type w} [Group W] [TopologicalSpace W] [DiscreteTopology W]
  (a : Gal(K/F) →* MulAut W)

/-- All elements of a finite discrete group are fixed over one finite extension
when the orbit maps are continuous. -/
theorem exists_fixingSubgroup_action [Finite W] (ha : ∀ x : W, Continuous fun σ => a σ x) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ ∀ σ ∈ E.fixingSubgroup, a σ = 1 := by
  have ho : IsOpen (⋂ x : W, {σ : Gal(K/F) | a σ x = x}) :=
    isOpen_iInter_of_finite fun x => (isOpen_discrete {x}).preimage (ha x)
  have h1 : (1 : Gal(K/F)) ∈ ⋂ x : W, {σ : Gal(K/F) | a σ x = x} :=
    Set.mem_iInter.mpr fun x => by simp
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff F K _).mp (ho.mem_nhds h1)
  exact ⟨E, hE, fun σ h => MulEquiv.ext fun x => Set.mem_iInter.mp (hs h) x⟩

/-- A continuous discrete-valued cocycle is trivial over a finite extension. -/
theorem exists_fixingSubgroup_cocycle (c : Gal(K/F) → W)
    (hc : ∀ σ τ, c (σ * τ) = c σ * a σ (c τ)) (hcont : Continuous c) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ ∀ σ ∈ E.fixingSubgroup, c σ = 1 := by
  have h1 : c 1 = 1 := by
    have h := hc 1 1
    rw [one_mul, map_one, MulAut.one_apply] at h
    exact mul_left_cancel (h.symm.trans (mul_one (c 1)).symm)
  have hmem : c ⁻¹' {1} ∈ 𝓝 (1 : Gal(K/F)) :=
    ((isOpen_discrete {1}).preimage hcont).mem_nhds h1
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff F K _).mp hmem
  exact ⟨E, hE, fun _ h => hs h⟩

end Continuity

/-- Continuous `Z¹` is finite, with no commutativity or trivial action assumption. -/
theorem finiteContinuousGaloisCocycles : FiniteContinuousGaloisCocyclesStatement.{u,v,w} := by
  intro F _ _ _ _ _ K _ _ _ W _ _ _ _ a ha
  apply (finiteGaloisCocycles F K W a (exists_fixingSubgroup_action a ha)).subset
  rintro c ⟨hc, hcont⟩
  exact ⟨hc, exists_fixingSubgroup_cocycle a c hc hcont⟩

/-- Bounded Galois descent and finiteness in the fixing-subgroup and topological forms. -/
theorem finiteGaloisCocyclesAndBound : FiniteGaloisCocyclesStatement.{u,v,w} :=
  ⟨galoisCocycleBound, finiteGaloisCocycles, finiteContinuousGaloisCocycles⟩

end Langlands.LocalField
