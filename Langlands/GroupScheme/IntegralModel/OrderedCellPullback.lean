import Langlands.BruhatTits.IntegralModels.OrderedIntegralOpenCellProof
import Langlands.GroupScheme.IntegralModel.IntegralPointIsoCriterion
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.Rational.OrderedProductMaps
import Langlands.GroupScheme.Rational.OrderedProductBaseChange
import Langlands.GroupScheme.ProductProperties
import Langlands.GroupScheme.KernelOrderedProductChart
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelOrderedCell

/-! # Ordered open cells pulled back along a model homomorphism

Let `π : M → M₀` be a homomorphism of integral models of the same group `G` extending the
identity, over a strictly Henselian discrete valuation ring. Suppose the ordered
multiplication of a finite family of factor models of `M₀` is an open immersion, and the
factors have refinements `N i → N₀ i` (extending the identity of the factor groups) mapping
to `M`. If `M` is smooth and every integral point of `M` whose image in `M₀` lies in the cell
has integral factors in the refined models, the ordered multiplication of the refined
factors is an open immersion into `M`: it is an isomorphism onto the preimage of the cell.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open RelativeRoot

section Products

variable {S : Scheme.{u}} {n : ℕ}

/-- Base change of a product factor map is the product factor map of the base-changed
factor homomorphisms, after the canonical product comparisons. -/
theorem finiteProductBaseChangeIso_productFactorMap {C : Scheme.{u}} (b : C ⟶ S)
    {I : Type} [Finite I] {A A' : I → GroupScheme S} (p : ∀ i, A i ⟶ A' i) :
    (finiteProductBaseChangeIso b A).inv ≫ (Over.pullback b).map (productFactorMap p) ≫
        (finiteProductBaseChangeIso b A').hom =
      productFactorMap (fun i => (GroupScheme.baseChange b).map (p i)) := by
  apply Fan.IsLimit.hom_ext (finiteProductIsLimit _)
  intro i
  change _ ≫ (Pi.π (fun i => (GroupScheme.baseChange b).obj (A' i)) i).hom.hom =
    _ ≫ (Pi.π (fun i => (GroupScheme.baseChange b).obj (A' i)) i).hom.hom
  rw [productFactorMap_π, Category.assoc, Category.assoc, finiteProductBaseChangeIso_hom_π]
  change (finiteProductBaseChangeIso b A).inv ≫ (Over.pullback b).map (productFactorMap p) ≫
      (Over.pullback b).map (Pi.π A' i).hom.hom = _
  rw [← Functor.map_comp, productFactorMap_π, Functor.map_comp]
  exact finiteProductBaseChangeIso_inv_π_assoc b A i _

end Products

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))}
    {M M₀ : IntegralModel R K G} (π : M.Hom M₀ (𝟙 G))
    {n : ℕ} {A : Fin n → GroupScheme (Spec (CommRingCat.of K))} (incl : ∀ i, A i ⟶ G)
    (N N₀ : ∀ i, IntegralModel R K (A i))
    (φ : ∀ i, (N i).Hom M (incl i)) (φ₀ : ∀ i, (N₀ i).Hom M₀ (incl i))
    (τ : ∀ i, (N i).Hom (N₀ i) (𝟙 (A i)))

omit [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)] in
/-- The refined factor maps followed by `π` are the transitions followed by the coarse
factor maps: both extend the same generic map. -/
theorem factor_comp_eq (i : Fin n) :
    (φ i).hom ≫ π.hom = (τ i).hom ≫ (φ₀ i).hom := by
  apply hom_eq_of_generic
  apply (cancel_mono M₀.genericIso.hom).mp
  simp only [Functor.map_comp, Category.assoc, π.generic_comm, (φ₀ i).generic_comm]
  rw [← Category.assoc, (φ i).generic_comm, ← Category.assoc, (τ i).generic_comm]
  simp only [Category.comp_id]

omit [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)] in
/-- The ordered-multiplication square over `π`. -/
theorem orderedMultiplication_comp_π :
    orderedMultiplication (fun i => (φ i).hom) ≫ π.hom.hom.hom =
      productFactorMap (fun i => (τ i).hom) ≫ orderedMultiplication (fun i => (φ₀ i).hom) :=
  (orderedMultiplication_map _ _ π.hom _ (factor_comp_eq π incl N N₀ φ φ₀ τ)).symm

/-- The comparison map from the refined product into the pullback of the coarse cell. -/
def cellPullbackLift :
    (∏ᶜ fun i => (N i).group).X ⟶
      pullback π.hom.hom.hom (orderedMultiplication fun i => (φ₀ i).hom) :=
  pullback.lift (orderedMultiplication fun i => (φ i).hom)
    (productFactorMap fun i => (τ i).hom) (orderedMultiplication_comp_π π incl N N₀ φ φ₀ τ)

omit [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)] in
@[reassoc (attr := simp)]
theorem cellPullbackLift_fst :
    cellPullbackLift π incl N N₀ φ φ₀ τ ≫ pullback.fst _ _ =
      orderedMultiplication fun i => (φ i).hom :=
  pullback.lift_fst _ _ _

omit [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)] in
@[reassoc (attr := simp)]
theorem cellPullbackLift_snd :
    cellPullbackLift π incl N N₀ φ φ₀ τ ≫ pullback.snd _ _ =
      productFactorMap fun i => (τ i).hom :=
  pullback.lift_snd _ _ _

omit [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)] in
/-- Composition with a model homomorphism extending the identity is injective on
integral sections. -/
theorem comp_hom_injective {x y : M.integralSections}
    (h : x ≫ π.hom.hom.hom = y ≫ π.hom.hom.hom) : x = y := by
  apply M.integralPointMap_injective
  have hx := π.integralPointMap_naturality x
  have hy := π.integralPointMap_naturality y
  change M₀.integralPointMap (x ≫ π.hom.hom.hom) = _ at hx
  change M₀.integralPointMap (y ≫ π.hom.hom.hom) = _ at hy
  rw [h] at hx
  rw [hx] at hy
  simpa [rationalPoints.map] using hy

/-- **Pulled-back ordered open cell.** If the coarse ordered multiplication is an open
immersion, `M` is smooth, and every integral point of `M` mapping into the coarse cell has
integral refined factors, then the comparison map from the refined product to the pullback
of the coarse cell is an isomorphism. -/
theorem isIso_cellPullbackLift
    (hcell : IsOpenImmersion (orderedMultiplication fun i => (φ₀ i).hom).left)
    (hM : M.IsSmooth)
    (hlift : ∀ (g : M.integralSections) (y : ∀ i, (N₀ i).integralSections),
      g ≫ π.hom.hom.hom = orderedPoints (fun i => (φ₀ i).hom) y →
      ∀ i, ∃ x : (N i).integralSections, x ≫ (τ i).hom.hom.hom = y i) :
    IsIso (cellPullbackLift π incl N N₀ φ φ₀ τ) := by
  set p := π.hom.hom.hom
  set mu₀ := orderedMultiplication fun i => (φ₀ i).hom
  have hpb : IsPullback (pullback.fst p mu₀).left (pullback.snd p mu₀).left p.left mu₀.left :=
    (Over.forget _).map_isPullback (IsPullback.of_hasPullback p mu₀)
  have hfst : IsOpenImmersion (pullback.fst p mu₀).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip hcell
  have hsnd : IsAffineHom (pullback.snd p mu₀).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) hpb inferInstance
  have : IsAffineHom (∏ᶜ fun i => (N₀ i).group).X.hom :=
    Langlands.BruhatTits.IntegralModels.OrderedIntegralOpenCell.prop_finiteProduct_hom @IsAffineHom _ fun _ => inferInstance
  have : IsAffineHom (∏ᶜ fun i => (N i).group).X.hom :=
    Langlands.BruhatTits.IntegralModels.OrderedIntegralOpenCell.prop_finiteProduct_hom @IsAffineHom _ fun _ => inferInstance
  have : Flat (∏ᶜ fun i => (N i).group).X.hom :=
    Langlands.BruhatTits.IntegralModels.OrderedIntegralOpenCell.prop_finiteProduct_hom @Flat _ fun _ => inferInstance
  have : IsAffine (∏ᶜ fun i => (N i).group).X.left :=
    isAffine_of_isAffineHom (∏ᶜ fun i => (N i).group).X.hom
  have : IsAffineHom (pullback p mu₀).hom := by
    rw [← Over.w (pullback.snd p mu₀)]
    infer_instance
  have : IsAffine (pullback p mu₀).left := isAffine_of_isAffineHom (pullback p mu₀).hom
  have : Smooth M.group.X.hom := hM
  have : Smooth (pullback p mu₀).hom := by
    rw [← Over.w (pullback.fst p mu₀)]
    infer_instance
  apply IntegralPointIsoCriterion.isIso_of_isIso_baseChange_of_forall_exists_comp_eq (K := K)
  · -- the generic fibre
    set b := Spec.algebraMap R K
    have hp : IsIso ((Over.pullback b).map p) := by
      have h : (GroupScheme.baseChange b).map π.hom = M.genericIso.hom ≫ M₀.genericIso.inv := by
        rw [← cancel_mono M₀.genericIso.hom, π.generic_comm]
        simp
      have : IsIso ((GroupScheme.baseChange b).map π.hom) := by rw [h]; infer_instance
      exact Functor.map_isIso (Grp.forget _) ((GroupScheme.baseChange b).map π.hom)
    have hpbK := (Over.pullback b).map_isPullback (IsPullback.of_hasPullback p mu₀)
    have hsndK : IsIso ((Over.pullback b).map (pullback.snd p mu₀)) :=
      hpbK.isIso_snd_of_isIso
    have hτ : ∀ i, IsIso ((GroupScheme.baseChange b).map (τ i).hom) := by
      intro i
      have h : (GroupScheme.baseChange b).map (τ i).hom = (N i).genericIso.hom ≫ (N₀ i).genericIso.inv := by
        rw [← cancel_mono (N₀ i).genericIso.hom, (τ i).generic_comm]
        simp
      rw [h]
      infer_instance
    have hpf : IsIso (productFactorMap fun i => (GroupScheme.baseChange b).map (τ i).hom) :=
      Functor.map_isIso (Grp.forget _) (Limits.Pi.map fun i => (GroupScheme.baseChange b).map (τ i).hom)
    rw [← finiteProductBaseChangeIso_productFactorMap] at hpf
    have hpf' : IsIso ((Over.pullback b).map (productFactorMap fun i => (τ i).hom)) := by
      have e : (Over.pullback b).map (productFactorMap fun i => (τ i).hom) =
          (finiteProductBaseChangeIso b _).hom ≫
            ((finiteProductBaseChangeIso b _).inv ≫
              (Over.pullback b).map (productFactorMap fun i => (τ i).hom) ≫
                (finiteProductBaseChangeIso b _).hom) ≫ (finiteProductBaseChangeIso b _).inv := by
        simp
      rw [e]
      infer_instance
    have hcomp : (Over.pullback b).map (cellPullbackLift π incl N N₀ φ φ₀ τ) ≫
        (Over.pullback b).map (pullback.snd p mu₀) =
          (Over.pullback b).map (productFactorMap fun i => (τ i).hom) := by
      rw [← Functor.map_comp, cellPullbackLift_snd]
    have : IsIso ((Over.pullback b).map (cellPullbackLift π incl N N₀ φ φ₀ τ) ≫
        (Over.pullback b).map (pullback.snd p mu₀)) := by
      rw [hcomp]
      exact hpf'
    exact IsIso.of_isIso_comp_right _ ((Over.pullback b).map (pullback.snd p mu₀))
  · intro y
    have hy := congrArg (fun f => y ≫ f) (pullback.condition (f := p) (g := mu₀))
    simp only at hy
    rw [← Category.assoc, ← Category.assoc, comp_orderedMultiplication] at hy
    choose x hx using hlift (y ≫ pullback.fst p mu₀) _ hy
    refine ⟨(finiteProductPointsEquiv _ _).symm x, ?_⟩
    have hsnd' : (finiteProductPointsEquiv _ _).symm x ≫ productFactorMap (fun i => (τ i).hom) =
        y ≫ pullback.snd p mu₀ := by
      rw [finiteProductPointsEquiv_symm_productFactorMap]
      apply (finiteProductPointsEquiv _ _).injective
      rw [MulEquiv.apply_symm_apply]
      funext i
      exact hx i
    apply pullback.hom_ext
    · rw [Category.assoc, cellPullbackLift_fst]
      apply comp_hom_injective π
      rw [Category.assoc, orderedMultiplication_comp_π π incl N N₀ φ φ₀ τ, ← Category.assoc,
        hsnd', Category.assoc, Category.assoc, pullback.condition]
    · rw [Category.assoc, cellPullbackLift_snd, hsnd']

/-- **Ordered open cell of the refinement.** Under the hypotheses of
`isIso_cellPullbackLift`, the ordered multiplication of the refined factors is an open
immersion into `M`. -/
theorem isOpenImmersion_orderedMultiplication_of_cellPullback
    (hcell : IsOpenImmersion (orderedMultiplication fun i => (φ₀ i).hom).left)
    (hM : M.IsSmooth)
    (hlift : ∀ (g : M.integralSections) (y : ∀ i, (N₀ i).integralSections),
      g ≫ π.hom.hom.hom = orderedPoints (fun i => (φ₀ i).hom) y →
      ∀ i, ∃ x : (N i).integralSections, x ≫ (τ i).hom.hom.hom = y i) :
    IsOpenImmersion (orderedMultiplication fun i => (φ i).hom).left := by
  have hiso := isIso_cellPullbackLift π incl N N₀ φ φ₀ τ hcell hM hlift
  have hpb : IsPullback (pullback.fst π.hom.hom.hom (orderedMultiplication fun i => (φ₀ i).hom)).left
      (pullback.snd π.hom.hom.hom (orderedMultiplication fun i => (φ₀ i).hom)).left
      π.hom.hom.hom.left (orderedMultiplication fun i => (φ₀ i).hom).left :=
    (Over.forget _).map_isPullback (IsPullback.of_hasPullback _ _)
  have hfst : IsOpenImmersion
      (pullback.fst π.hom.hom.hom (orderedMultiplication fun i => (φ₀ i).hom)).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip hcell
  have : IsIso (cellPullbackLift π incl N N₀ φ φ₀ τ).left :=
    Functor.map_isIso (Over.forget _) (cellPullbackLift π incl N N₀ φ φ₀ τ)
  rw [← cellPullbackLift_fst π incl N N₀ φ φ₀ τ, Over.comp_left]
  infer_instance

omit [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)] in
/-- **Integral factors from a factorization of generic points.** Suppose the coarse ordered
multiplication is an open immersion and every integral point of `M` is, in `G(K)`, the
ordered product of the generic points of integral points of the refined factors `N i`.
Then every integral point of `M` whose image in `M₀` is an ordered product of integral
points `y i` of the coarse factors has `y i` in the image of `N i`: the coarse coordinates
are unique, because an open immersion is a monomorphism. -/
theorem exists_cellLift_of_factorization
    (hcell : IsOpenImmersion (orderedMultiplication fun i => (φ₀ i).hom).left)
    (hfac : ∀ g : M.integralSections, ∃ z : ∀ i, (N i).integralSections,
      M.integralPointMap g =
        (List.ofFn fun i => rationalPoints.map (incl i) ((N i).integralPointMap (z i))).prod)
    (g : M.integralSections) (y : ∀ i, (N₀ i).integralSections)
    (hgy : g ≫ π.hom.hom.hom = orderedPoints (fun i => (φ₀ i).hom) y) :
    ∀ i, ∃ x : (N i).integralSections, x ≫ (τ i).hom.hom.hom = y i := by
  obtain ⟨z, hz⟩ := hfac g
  have hτ : ∀ i, (N₀ i).integralPointMap (z i ≫ (τ i).hom.hom.hom) =
      (N i).integralPointMap (z i) := by
    intro i
    have h := (τ i).integralPointMap_naturality (z i)
    change (N₀ i).integralPointMap (z i ≫ (τ i).hom.hom.hom) = _ at h
    simpa [rationalPoints.map] using h
  have hπ : M₀.integralPointMap (g ≫ π.hom.hom.hom) = M.integralPointMap g := by
    have h := π.integralPointMap_naturality g
    change M₀.integralPointMap (g ≫ π.hom.hom.hom) = _ at h
    simpa [rationalPoints.map] using h
  have hgen : M₀.integralPointMap (orderedPoints (fun i => (φ₀ i).hom)
        (fun i => z i ≫ (τ i).hom.hom.hom)) =
      M₀.integralPointMap (orderedPoints (fun i => (φ₀ i).hom) y) := by
    rw [← hgy, hπ, hz, integralPointMap_orderedPoints]
    simp only [hτ]
  have heq := M₀.integralPointMap_injective hgen
  have : Mono (orderedMultiplication fun i => (φ₀ i).hom) := Over.mono_of_mono_left _
  have hprod : (finiteProductPointsEquiv _ _).symm (fun i => z i ≫ (τ i).hom.hom.hom) =
      (finiteProductPointsEquiv _ _).symm y := by
    apply (cancel_mono (orderedMultiplication fun i => (φ₀ i).hom)).mp
    rw [comp_orderedMultiplication, comp_orderedMultiplication, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
    exact heq
  intro i
  refine ⟨z i, ?_⟩
  have h := congrArg (fun w => finiteProductPointsEquiv _ _ w i) hprod
  simpa only [MulEquiv.apply_symm_apply] using h

omit [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)] in
/-- **Integral factors when the coarse factors have no more points.** If every integral point of
each coarse factor `N₀ i` is an integral point of the refined factor `N i`, the lifting
hypothesis of `isIso_cellPullbackLift` holds, coordinate by coordinate. -/
theorem exists_cellLift_of_integralPoints_le
    (hle : ∀ i, (N₀ i).integralPoints ≤ (N i).integralPoints)
    (g : M.integralSections) (y : ∀ i, (N₀ i).integralSections)
    (_hgy : g ≫ π.hom.hom.hom = orderedPoints (fun i => (φ₀ i).hom) y) :
    ∀ i, ∃ x : (N i).integralSections, x ≫ (τ i).hom.hom.hom = y i := by
  intro i
  obtain ⟨x, hx⟩ := hle i ⟨y i, rfl⟩
  refine ⟨x, (N₀ i).integralPointMap_injective ?_⟩
  have h := (τ i).integralPointMap_naturality x
  change (N₀ i).integralPointMap (x ≫ (τ i).hom.hom.hom) = _ at h
  rw [h, hx]
  simp [rationalPoints.map]

include π τ in
/-- **Ordered open cell of the refinement from a factorization.** If the coarse ordered
multiplication is an open immersion, `M` is smooth, and every integral point of `M` is the
ordered product of generic points of integral points of the refined factors, then the
ordered multiplication of the refined factors is an open immersion into `M`. -/
theorem isOpenImmersion_orderedMultiplication_of_factorization
    (hcell : IsOpenImmersion (orderedMultiplication fun i => (φ₀ i).hom).left)
    (hM : M.IsSmooth)
    (hfac : ∀ g : M.integralSections, ∃ z : ∀ i, (N i).integralSections,
      M.integralPointMap g =
        (List.ofFn fun i => rationalPoints.map (incl i) ((N i).integralPointMap (z i))).prod) :
    IsOpenImmersion (orderedMultiplication fun i => (φ i).hom).left :=
  isOpenImmersion_orderedMultiplication_of_cellPullback π incl N N₀ φ φ₀ τ hcell hM
    (exists_cellLift_of_factorization π incl N N₀ φ₀ τ hcell hfac)

end Langlands.GroupScheme.IntegralModel
