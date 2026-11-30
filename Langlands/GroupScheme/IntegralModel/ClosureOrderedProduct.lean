import Langlands.GroupScheme.IntegralModel.ClosedImmersionCriterion
import Langlands.GroupScheme.Rational.OrderedProductBaseChange
import Langlands.GroupScheme.Rational.SplitUnipotentTransport
import Langlands.GroupScheme.Reductive.RootFactorCell
import Langlands.BruhatTits.IntegralModels.OrderedIntegralOpenCellProof

/-! # Schematic closures with an ordered product decomposition

The final block of an immersive ordered product of group schemes is immersive
(`isImmersion_orderedMultiplication_tail`). Over a Henselian discrete valuation ring with
algebraically closed residue field, if the ordered product of smooth models of the factors of
a closed subgroup `U` of the generic fibre is an immersion and accounts for the integral
points of `U`, then the schematic closure of `U` is smooth and is the image of the product
(`smooth_closureModel_and_exists_orderedMultiplication_iso`). -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

section TailInsertion

variable {B : Scheme.{u}} {I : Type*} (Q : I → GroupScheme B) {a b : ℕ}
  (idx : Fin (a + (b + 1)) → I) (τ : Fin b → I) (hτ : ∀ k, idx (Fin.natAdd a k.succ) = τ k)

/-- The insertion of a final block of factors into a finite product of group schemes. The
factors are indexed through `idx : Fin (a + (b + 1)) → I`, and the block is indexed through
`τ : Fin b → I`, with `idx (a + 1 + k) = τ k`: the coordinate of index `a + 1 + k` is the
`k`-th factor of the block, and the first `a + 1` coordinates are the unit. -/
def tailInsertion : (∏ᶜ fun k => Q (τ k)).X ⟶ (∏ᶜ fun i => Q (idx i)).X :=
  (RelativeRoot.finiteProductPointsEquiv (fun i => Q (idx i)) _).symm
    (Fin.addCases (motive := fun i => (∏ᶜ fun k => Q (τ k)).X ⟶ (Q (idx i)).X)
      (fun _ => 1)
      (Fin.cases (motive := fun i => (∏ᶜ fun k => Q (τ k)).X ⟶ (Q (idx (Fin.natAdd a i))).X)
        1 fun k => (Pi.π (fun k => Q (τ k)) k).hom.hom ≫
          eqToHom (congrArg (fun o => (Q o).X) (hτ k).symm)))

/-- The projection of a finite product onto a final block of factors, a retraction of
`tailInsertion`. -/
def tailProjection : (∏ᶜ fun i => Q (idx i)).X ⟶ (∏ᶜ fun k => Q (τ k)).X :=
  (RelativeRoot.finiteProductPointsEquiv (fun k => Q (τ k)) _).symm fun k =>
    (Pi.π (fun i => Q (idx i)) (Fin.natAdd a k.succ)).hom.hom ≫
      eqToHom (congrArg (fun o => (Q o).X) (hτ k))

theorem tailInsertion_tailProjection :
    tailInsertion Q idx τ hτ ≫ tailProjection Q idx τ hτ = 𝟙 _ := by
  apply (RelativeRoot.finiteProductPointsEquiv (fun k => Q (τ k)) _).injective
  funext k
  simp only [tailProjection, RelativeRoot.finiteProductPointsEquiv_apply, Category.assoc,
    RelativeRoot.finiteProductPointsEquiv_symm_π, Category.id_comp]
  rw [← Category.assoc, tailInsertion, RelativeRoot.finiteProductPointsEquiv_symm_π,
    Fin.addCases_right, Fin.cases_succ, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- A tail insertion is a section of a morphism, hence an immersion. -/
instance isImmersion_tailInsertion : IsImmersion (tailInsertion Q idx τ hτ).left := by
  have : IsImmersion ((tailInsertion Q idx τ hτ).left ≫ (tailProjection Q idx τ hτ).left) := by
    rw [← Over.comp_left, tailInsertion_tailProjection, Over.id_left]
    infer_instance
  exact IsImmersion.of_comp _ (tailProjection Q idx τ hτ).left

private theorem list_ofFn_add_castAdd {α : Type*} {m n : ℕ} (f : Fin (m + n) → α) :
    List.ofFn f =
      List.ofFn (fun i => f (Fin.castAdd n i)) ++ List.ofFn (fun j => f (Fin.natAdd m j)) :=
  List.ofFn_add

private theorem eqToHom_comp_hom {G : GroupScheme B} (φ : ∀ o, Q o ⟶ G) {o o' : I}
    (h : o' = o) : eqToHom (congrArg (fun o => (Q o).X) h) ≫ (φ o).hom.hom = (φ o').hom.hom := by
  subst h
  exact Category.id_comp _

/-- Ordered multiplication restricted to an inserted final block is the ordered
multiplication of the block. -/
theorem tailInsertion_orderedMultiplication {G : GroupScheme B} (φ : ∀ o, Q o ⟶ G) :
    tailInsertion Q idx τ hτ ≫ RelativeRoot.orderedMultiplication (fun i => φ (idx i)) =
      RelativeRoot.orderedMultiplication (fun k => φ (τ k)) := by
  rw [tailInsertion, RelativeRoot.finiteProductPointsEquiv_symm_orderedMultiplication,
    RelativeRoot.orderedPoints, list_ofFn_add_castAdd, List.prod_append, List.ofFn_succ,
    List.prod_cons]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.cases_zero, Fin.cases_succ,
    MonObj.one_comp, List.ofFn_const, List.prod_replicate, one_pow, one_mul, Category.assoc]
  unfold RelativeRoot.orderedMultiplication
  refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
  exact congrArg (fun f => (Pi.π (fun k => Q (τ k)) k).hom.hom ≫ f)
    (eqToHom_comp_hom Q φ (hτ k).symm)

/-- **The final block of an immersive ordered product is immersive.** If the ordered
multiplication of the family `φ (idx i)`, `i : Fin (a + (b + 1))`, is an immersion, then so is
the ordered multiplication of the final block `φ (τ k)`, `k : Fin b`, where
`idx (a + 1 + k) = τ k`. -/
theorem isImmersion_orderedMultiplication_tail {G : GroupScheme B} (φ : ∀ o, Q o ⟶ G)
    (hτ : ∀ k, idx (Fin.natAdd a k.succ) = τ k)
    [IsImmersion (RelativeRoot.orderedMultiplication (fun i => φ (idx i))).left] :
    IsImmersion (RelativeRoot.orderedMultiplication (fun k => φ (τ k))).left := by
  rw [← tailInsertion_orderedMultiplication Q idx τ hτ φ, Over.comp_left]
  infer_instance

end TailInsertion

namespace IntegralModel

open SchematicClosureConstruction

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {G U : GroupScheme (Spec (CommRingCat.of K))} {n : ℕ}
  {A : Fin n → GroupScheme (Spec (CommRingCat.of K))}

/-- **Schematic closure with an ordered product decomposition.** Let `R` be a Henselian
discrete valuation ring with algebraically closed residue field and fraction field `K`, `M` an
integral model of `G`, and `jU : U ⟶ G` a closed immersion such that the ordered multiplication
of `incl k : A k ⟶ G` is an isomorphism onto `U` followed by `jU`. Let `φ k : N k ⟶ M` be
morphisms of integral models extending `incl k`, with every `N k` smooth, such that

* the ordered multiplication `∏ₖ N k ⟶ M` of the `φ k` is an immersion, and
* every integral point of `M` lying in `U(K)` is an ordered product of integral points of the
  `N k`.

Then the schematic closure of `U` in `M` is smooth, and the ordered multiplication of the `φ k`
is an isomorphism onto it followed by its inclusion. -/
theorem smooth_closureModel_and_exists_orderedMultiplication_iso (M : IntegralModel R K G)
    (jU : U ⟶ G) [IsClosedImmersion jU.hom.hom.left] (incl : ∀ k, A k ⟶ G)
    (eK : (∏ᶜ A).X ≅ U.X) (heK : eK.hom ≫ jU.hom.hom = RelativeRoot.orderedMultiplication incl)
    (N : ∀ k, IntegralModel R K (A k)) (hN : ∀ k, (N k).IsSmooth) (φ : ∀ k, (N k).Hom M (incl k))
    [IsImmersion (RelativeRoot.orderedMultiplication fun k => (φ k).hom).left]
    (hpts : ∀ g ∈ M.integralPoints, g ∈ (rationalPoints.map jU).range →
      ∃ x : ∀ k, rationalPoints (A k), (∀ k, x k ∈ (N k).integralPoints) ∧
        (List.ofFn fun k => rationalPoints.map (incl k) (x k)).prod = g) :
    Smooth (closureModel M jU).group.X.hom ∧
      ∃ e : (∏ᶜ fun k => (N k).group).X ≅ (closureModel M jU).group.X,
        e.hom ≫ (closureModelHom M jU).hom.hom.hom =
          RelativeRoot.orderedMultiplication fun k => (φ k).hom := by
  let b := Spec.algebraMap R K
  let NG : Fin n → GroupScheme (Spec (CommRingCat.of R)) := fun k => (N k).group
  let P := ∏ᶜ NG
  let C := closureModel M jU
  let c := closureModelHom M jU
  let g := RelativeRoot.orderedMultiplication fun k => (φ k).hom
  have hc : IsClosedSubgroup c.hom := (closureModelHom_isSchematicClosure M jU).1
  have : IsClosedImmersion c.hom.hom.hom.left := hc
  have : Mono c.hom.hom.hom := Over.mono_of_mono_left _
  have : ∀ k, Smooth (NG k).X.hom := hN
  have : Smooth P.X.hom := RootFactorCell.smooth_finiteProduct NG this
  have : IsAffineHom P.X.hom :=
    BruhatTits.IntegralModels.OrderedIntegralOpenCell.prop_finiteProduct_hom @IsAffineHom NG
      (fun k => inferInstance)
  have : IsAffine P.X.left := isAffine_of_isAffineHom P.X.hom
  have : IsAffine C.group.X.left := isAffine_of_isAffineHom C.group.X.hom
  -- The generic fibre of the ordered multiplication factors through the closure by an
  -- isomorphism.
  let ψK : (Over.pullback b).obj P.X ≅ (Over.pullback b).obj C.group.X :=
    RelativeRoot.finiteProductBaseChangeIso b NG ≪≫
      (Grp.forget _).mapIso (Pi.mapIso fun k => (N k).genericIso) ≪≫ eK ≪≫
      (Grp.forget _).mapIso C.genericIso.symm
  have hcK : (Over.pullback b).map c.hom.hom.hom =
      C.genericIso.hom.hom.hom ≫ jU.hom.hom ≫ M.genericIso.inv.hom.hom := by
    have h := (Iso.eq_comp_inv _).mpr c.generic_comm
    have h' := congrArg (fun f => f.hom.hom) h
    simp only [Grp.comp_hom_hom, Category.assoc] at h'
    exact h'
  have hmap := RelativeRoot.orderedMultiplication_map
    (fun k => (GroupScheme.baseChange b).map (φ k).hom) incl M.genericIso.hom
    (fun k => (N k).genericIso.hom) (fun k => (φ k).generic_comm)
  have hgK : (Over.pullback b).map g = ψK.hom ≫ (Over.pullback b).map c.hom.hom.hom := by
    have hCi : C.genericIso.inv.hom.hom ≫ C.genericIso.hom.hom.hom = 𝟙 _ := by
      rw [← Grp.comp_hom_hom, Iso.inv_hom_id]
      rfl
    have hMi : M.genericIso.hom.hom.hom ≫ M.genericIso.inv.hom.hom = 𝟙 _ := by
      rw [← Grp.comp_hom_hom, Iso.hom_inv_id]
      rfl
    rw [hcK, ← RelativeRoot.orderedMultiplication_baseChange b (fun k => (φ k).hom)]
    change _ = (RelativeRoot.finiteProductBaseChangeIso b NG).hom ≫
      RelativeRoot.productFactorMap (fun k => (N k).genericIso.hom) ≫ eK.hom ≫
        C.genericIso.inv.hom.hom ≫ C.genericIso.hom.hom.hom ≫ jU.hom.hom ≫
          M.genericIso.inv.hom.hom
    rw [reassoc_of% hCi, reassoc_of% heK, reassoc_of% hmap, hMi, Category.comp_id]
  -- Factor the ordered multiplication through the closure.
  let adj := Over.mapPullbackAdj b
  let pP : (Over.map b).obj ((Over.pullback b).obj P.X) ⟶ P.X := (adj.homEquiv _ _).symm (𝟙 _)
  have : IsSchemeTheoreticallyDominant pP.left := by
    have hpP : pP = adj.counit.app P.X := by
      simp only [pP, Adjunction.homEquiv_counit]
      exact (congrArg (· ≫ adj.counit.app P.X) ((Over.map b).map_id _)).trans
        (Category.id_comp _)
    rw [hpP]
    change IsSchemeTheoreticallyDominant (pullback.fst P.X.hom b)
    infer_instance
  let h : (Over.map b).obj ((Over.pullback b).obj P.X) ⟶ C.group.X :=
    (adj.homEquiv _ _).symm ψK.hom
  have he : pP ≫ g = h ≫ c.hom.hom.hom := by
    simp only [pP, h, ← Adjunction.homEquiv_naturality_right_symm, Category.id_comp, hgK]
  obtain ⟨a, ha⟩ := exists_over_factor_of_schematic_precomp c.hom.hom.hom pP g h he
  have haψ : (Over.pullback b).map a = ψK.hom := by
    have : Mono ((Over.pullback b).map c.hom.hom.hom) := inferInstance
    apply (cancel_mono ((Over.pullback b).map c.hom.hom.hom)).mp
    rw [← Functor.map_comp, ha, hgK]
  have haK : IsIso ((Over.pullback b).map a) := by
    rw [haψ]
    infer_instance
  have : IsImmersion (a ≫ c.hom.hom.hom).left := by
    rw [ha]
    infer_instance
  -- Every integral point of the closure lifts to the product.
  have hlift : ∀ y : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ C.group.X, ∃ x, x ≫ a = y := by
    intro y
    have hy : M.integralPointMap (rationalPoints.map c.hom y) =
        rationalPoints.map jU (C.integralPointMap y) := c.integralPointMap_naturality y
    obtain ⟨x, hxN, hxprod⟩ := hpts _ ⟨_, rfl⟩ ⟨_, hy.symm⟩
    choose x' hx' using hxN
    refine ⟨(RelativeRoot.finiteProductPointsEquiv NG _).symm x', ?_⟩
    apply (cancel_mono c.hom.hom.hom).mp
    rw [Category.assoc, ha, RelativeRoot.finiteProductPointsEquiv_symm_orderedMultiplication]
    apply M.integralPointMap_injective
    change M.integralPointMap (List.ofFn fun k => rationalPoints.map (φ k).hom (x' k)).prod =
      M.integralPointMap (rationalPoints.map c.hom y)
    rw [← hxprod, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
    change M.integralPointMap (rationalPoints.map (φ k).hom (x' k)) = _
    rw [(φ k).integralPointMap_naturality, hx' k]
  obtain ⟨hiso, hsm⟩ := isIso_and_smooth_of_isImmersion_comp a c.hom.hom.hom haK hlift
  exact ⟨hsm, asIso a, ha⟩

/-- The generic fibre of the schematic closure of a unipotent closed subgroup is unipotent. -/
theorem isUnipotent_closureModel_genericFibre {R K : Type u} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {G U : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G) (jU : U ⟶ G)
    [IsClosedImmersion jU.hom.hom.left] (hU : IsUnipotent U) :
    IsUnipotent ((GroupScheme.baseChange (Spec.algebraMap R K)).obj
      (closureModel M jU).group) :=
  IsUnipotent.of_iso (closureModel M jU).genericIso hU

end IntegralModel

end Langlands.GroupScheme
