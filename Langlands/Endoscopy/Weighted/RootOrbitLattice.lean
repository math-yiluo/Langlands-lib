import Langlands.Endoscopy.Weighted.RootOrbitUnits
import Langlands.GroupScheme.Torus.AbsoluteCharacterEquivalenceProof

/-! # The torus of a signed orbit of embeddings -/

noncomputable section
open scoped Classical Topology
namespace Langlands.Endoscopy.Weighted.RootOrbitUnits
open Filter GroupScheme Langlands.Algebra.SeparableTensor
open _root_.AlgebraicGeometry _root_.CategoryTheory
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] [Algebra F K]
  (τ : Gal(L/F)) (hτ : Function.Involutive τ)

/-- The lattice of integer functions that change sign under the root involution. -/
def signedLattice (K : Type) [Field K] [Algebra F K] : Submodule ℤ ((L →ₐ[F] K) → ℤ) where
  carrier := {m | ∀ i, m (i.comp τ.toAlgHom) = -m i}
  zero_mem' i := (neg_zero (G := ℤ)).symm
  add_mem' {x y} hx hy i := by simp only [Pi.add_apply, hx i, hy i, neg_add]
  smul_mem' n x hx i := by simp only [Pi.smul_apply, hx i, smul_neg]

/-- Action by permutation of embeddings. -/
def signedAction (K : Type) [Field K] [Algebra F K] :
    Representation ℤ Gal(K/F) (signedLattice τ K) where
  toFun σ :=
    { toFun m := ⟨embeddingPermutationRepresentation F L K σ m.val,
        fun i => m.property (σ.symm.toAlgHom.comp i)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem twice (i : L →ₐ[F] K) (hτ : Function.Involutive τ) :
    (i.comp τ.toAlgHom).comp τ.toAlgHom = i := AlgHom.ext fun y => congrArg i (hτ y)

/-- Coordinate character at an embedding, expressed by the signed difference
of the two unit vectors. -/
def generator (hτ : Function.Involutive τ) (i : L →ₐ[F] K) : signedLattice τ K :=
  ⟨fun j => (if j = i then 1 else 0) - (if j = i.comp τ.toAlgHom then 1 else 0), by
    intro j
    have h (i : L →ₐ[F] K) : j.comp τ.toAlgHom = i ↔ j = i.comp τ.toAlgHom := by
      constructor
      · rintro rfl
        exact (twice τ j hτ).symm
      · rintro rfl
        exact twice τ i hτ
    simp only [h, twice τ _ hτ, neg_sub]⟩

theorem generator_neg (i : L →ₐ[F] K) :
    generator τ hτ (i.comp τ.toAlgHom) = -generator τ hτ i := by
  apply Subtype.ext
  funext j
  simp only [generator, twice τ _ hτ, Submodule.coe_neg, Pi.neg_apply, neg_sub]

theorem generator_action (σ : Gal(K/F)) (i : L →ₐ[F] K) :
    signedAction τ K σ (generator τ hτ i) = generator τ hτ (σ.toAlgHom.comp i) := by
  apply Subtype.ext
  funext j
  have h (i : L →ₐ[F] K) : σ.symm.toAlgHom.comp j = i ↔ j = σ.toAlgHom.comp i :=
    (embeddingPermutation F L K σ).symm_apply_eq
  change (if σ.symm.toAlgHom.comp j = i then 1 else 0 : ℤ) -
    (if σ.symm.toAlgHom.comp j = i.comp τ.toAlgHom then 1 else 0) = _
  simp only [h]
  rfl

variable [FiniteDimensional F L]

theorem signedAction_smooth : IsSmooth (signedAction τ K) := by
  intro m
  let : TopologicalSpace (signedLattice τ K) := ⊥
  let : DiscreteTopology (signedLattice τ K) := ⟨rfl⟩
  apply (isSmoothVector_iff_continuous_orbitMap _ _).mpr
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have h : ∀ᶠ δ in 𝓝 σ, ∀ i : L →ₐ[F] K, δ.symm.toAlgHom.comp i = σ.symm.toAlgHom.comp i := by
    refine eventually_all.mpr fun i => ?_
    have : FiniteDimensional F i.fieldRange := i.equivFieldRange.toLinearEquiv.finiteDimensional
    have ho := i.fieldRange.fixingSubgroup_isOpen.preimage
      (show Continuous (fun δ : Gal(K/F) => σ * δ⁻¹) from continuous_const.mul continuous_inv)
    have hσ : σ ∈ (fun δ : Gal(K/F) => σ * δ⁻¹) ⁻¹'
        (i.fieldRange.fixingSubgroup : Set Gal(K/F)) := by simp
    filter_upwards [ho.mem_nhds hσ] with δ hd
    exact AlgHom.ext fun x => σ.eq_symm_apply.mpr
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hd (i x) ⟨x, rfl⟩)
  filter_upwards [h] with δ hd
  exact Subtype.ext (funext fun i => congrArg m.val (hd i))

/-- A torus with the prescribed absolute Galois character lattice. -/
structure OrbitTorus (τ : Gal(L/F)) (K : Type) [Field K] [Algebra F K] where
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  isTorus : IsTorus torus.toGrp
  chars : signedLattice τ K ≃+ characterLattice
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj torus)
  equivariant : ∀ σ m, chars (signedAction τ K σ m) =
    characterLattice.galoisRepresentation F K torus σ (chars m)

set_option backward.isDefEq.respectTransparency false in
/-- Realization by the absolute character anti-equivalence over the ground field. -/
def orbitTorus : OrbitTorus τ (SeparableClosure F) := by
  let A : FreeDiscreteGaloisModule F :=
    ⟨FGDiscreteGaloisModule.of _ (signedAction_smooth (K := SeparableClosure F) τ),
      inferInstanceAs (Module.Free ℤ (signedLattice τ (SeparableClosure F)))⟩
  let E := FieldTorus.characterFunctor F
  have : E.IsEquivalence := torusAbsoluteCharacterEquivalence F
  let T := E.objPreimage A
  let e := (freeDiscreteGaloisModuleProperty F).ι.mapIso (E.objObjPreimageIso A).symm
  let c : A.obj ≃ₗ[ℤ] (E.obj T).obj :=
    { (FGDiscreteGaloisModule.hom e.hom).toLinearMap with
      invFun := FGDiscreteGaloisModule.hom e.inv
      left_inv x := congrArg (fun f => FGDiscreteGaloisModule.hom f x) e.hom_inv_id
      right_inv x := congrArg (fun f => FGDiscreteGaloisModule.hom f x) e.inv_hom_id }
  exact ⟨T.unop.obj, T.unop.property, c.toAddEquiv, fun σ x =>
    LinearMap.congr_fun ((FGDiscreteGaloisModule.hom e.hom).isIntertwining' σ) x⟩

end Langlands.Endoscopy.Weighted.RootOrbitUnits
