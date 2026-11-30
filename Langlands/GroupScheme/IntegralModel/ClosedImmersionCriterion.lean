import Langlands.GroupScheme.IntegralModel.SchematicClosureProof
import Langlands.GroupScheme.IntegralModel.IntegralPointIsoCriterion
import Langlands.GroupScheme.IntegralModel.OrderedCellLemmas
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.AlgebraicGeometry.DvrSmoothFibers
import Langlands.GroupScheme.Rational.OrderedProductPoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Langlands.GroupScheme.Lie.SmoothOpenSubgroup

/-! # A closed-immersion criterion for integral models (Kaletha–Prasad Lemma 8.5.5) -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

section Category

/-- A morphism whose composite with a monomorphism is an isomorphism is itself an
isomorphism. -/
theorem isIso_of_isIso_comp_of_mono {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) [IsIso (f ≫ g)] [Mono g] : IsIso f := by
  have : IsSplitEpi g := IsSplitEpi.mk' ⟨inv (f ≫ g) ≫ f, by simp⟩
  have : IsIso g := isIso_of_mono_of_isSplitEpi g
  exact IsIso.of_isIso_comp_right f g

end Category

section Insertion

variable {B : Scheme.{u}} {n : ℕ} (P : Fin n → GroupScheme B)

/-- The insertion of one factor into a finite product of group schemes: the given coordinate
is the identity and all other coordinates are the unit. -/
def factorInsertion (i : Fin n) : (P i).X ⟶ (∏ᶜ P).X :=
  (RelativeRoot.finiteProductPointsEquiv P (P i).X).symm (Pi.mulSingle i (𝟙 _))

theorem factorInsertion_π (i : Fin n) :
    factorInsertion P i ≫ (Pi.π P i).hom.hom = 𝟙 _ := by
  rw [factorInsertion, RelativeRoot.finiteProductPointsEquiv_symm_π, Pi.mulSingle_eq_same]

/-- A factor insertion is a section of a projection, hence an immersion. -/
instance isImmersion_factorInsertion (i : Fin n) : IsImmersion (factorInsertion P i).left := by
  have : IsImmersion ((factorInsertion P i).left ≫ (Pi.π P i).hom.hom.left) := by
    rw [← Over.comp_left, factorInsertion_π, Over.id_left]
    infer_instance
  exact IsImmersion.of_comp _ ((Pi.π P i).hom.hom.left)

/-- Ordered multiplication restricted to one inserted factor is that factor's homomorphism. -/
theorem factorInsertion_orderedMultiplication {G : GroupScheme B} (j : ∀ r, P r ⟶ G)
    (i : Fin n) :
    factorInsertion P i ≫ RelativeRoot.orderedMultiplication j = (j i).hom.hom := by
  rw [factorInsertion, RelativeRoot.finiteProductPointsEquiv_symm_orderedMultiplication,
    RelativeRoot.orderedPoints, List.ofFn_eq_map,
    List.prod_map_eq_pow_single i _ (fun r hr _ => ?_),
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i), pow_one,
    Pi.mulSingle_eq_same, Category.id_comp]
  rw [Pi.mulSingle_eq_of_ne hr]
  exact MonObj.one_comp _

end Insertion

section General

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] in
/-- Let `a : X ⟶ C` and `c : C ⟶ N` be morphisms over `Spec R`, with `c` a closed immersion and
`C` flat. If `a ≫ c` is an immersion and the base change of `a` to `Spec K` is an isomorphism,
then `a` is an open immersion. -/
theorem isOpenImmersion_of_isImmersion_comp {X C N : Over (Spec (CommRingCat.of R))}
    (a : X ⟶ C) (c : C ⟶ N) [IsClosedImmersion c.left] [IsImmersion (a ≫ c).left]
    [Flat C.hom] (haK : IsIso ((Over.pullback (Spec.algebraMap R K)).map a)) :
    IsOpenImmersion a.left := by
  let b := Spec.algebraMap R K
  let e := (a ≫ c).left.liftCoborder
  let o := (a ≫ c).left.coborderRange.ι
  have heo : e ≫ o = a.left ≫ c.left := Scheme.Hom.liftCoborder_ι _
  let ℓ : X.left ⟶ pullback c.left o := pullback.lift a.left e heo.symm
  have : IsClosedImmersion ℓ := by
    have : IsClosedImmersion (ℓ ≫ pullback.snd c.left o) := by
      rw [pullback.lift_snd]
      infer_instance
    exact IsClosedImmersion.of_comp ℓ (pullback.snd _ _)
  let Y' : Over (Spec (CommRingCat.of R)) := Over.mk (pullback.fst c.left o ≫ C.hom)
  let v : Y' ⟶ C := Over.homMk (pullback.fst _ _) rfl
  let f' : X ⟶ Y' := Over.homMk ℓ (by
    change ℓ ≫ pullback.fst c.left o ≫ C.hom = X.hom
    rw [pullback.lift_fst_assoc]
    exact Over.w a)
  have hfv : f' ≫ v = a := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have : Flat Y'.hom := by
    change Flat (pullback.fst c.left o ≫ C.hom)
    infer_instance
  have : IsClosedImmersion f'.left := ‹IsClosedImmersion ℓ›
  have : Mono v := Over.mono_of_mono_left _
  have : IsIso ((Over.pullback b).map f') := by
    have : IsIso ((Over.pullback b).map f' ≫ (Over.pullback b).map v) := by
      rw [← Functor.map_comp, hfv]
      exact haK
    exact isIso_of_isIso_comp_of_mono _ ((Over.pullback b).map v)
  have : IsIso f' := isIso_of_isClosedImmersion_of_isIso_pullback f' this
  have : IsIso ℓ := (Over.forget _).map_isIso f'
  rw [← pullback.lift_fst a.left e heo.symm]
  infer_instance

variable [IsDiscreteValuationRing R] [IsAlgClosed (IsLocalRing.ResidueField R)]

/-- Let `R` be a discrete valuation ring with algebraically closed residue field, `C` a flat
group scheme locally of finite type over `Spec R`, and `a : X ⟶ C` an open immersion from a
smooth scheme over `Spec R` with an `R`-point, whose base change to `Spec K` is an
isomorphism. Then `C` is smooth over `Spec R`. -/
theorem smooth_of_isOpenImmersion_of_isIso_pullback {X : Over (Spec (CommRingCat.of R))}
    [Smooth X.hom] {C : GroupScheme (Spec (CommRingCat.of R))} [Flat C.X.hom]
    [LocallyOfFiniteType C.X.hom] (a : X ⟶ C.X) [IsOpenImmersion a.left]
    (haK : IsIso ((Over.pullback (Spec.algebraMap R K)).map a))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ X) : Smooth C.X.hom := by
  let b := Spec.algebraMap R K
  have : Smooth (pullback.snd C.X.hom b) := by
    have h := Over.w (inv ((Over.pullback b).map a))
    have : IsIso (inv ((Over.pullback b).map a)).left :=
      (Over.forget _).map_isIso (inv ((Over.pullback b).map a))
    change Smooth ((Over.pullback b).obj C.X).hom
    rw [← h]
    change Smooth ((inv ((Over.pullback b).map a)).left ≫ pullback.snd X.hom b)
    infer_instance
  let bk := Spec.algebraMap R (IsLocalRing.ResidueField R)
  let Ck := (GroupScheme.baseChange bk).obj C
  have : LocallyOfFiniteType Ck.X.hom := by
    change LocallyOfFiniteType (pullback.snd C.X.hom bk)
    infer_instance
  let ak : pullback X.hom bk ⟶ Ck.X.left :=
    pullback.map X.hom bk C.X.hom bk a.left (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id]; exact (Over.w a).symm) (by simp)
  have : IsOpenImmersion ak := Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _
  have hsmk : Smooth Ck.X.hom := by
    have : GrpObj (Over.mk Ck.X.hom) := inferInstanceAs (GrpObj Ck.X)
    apply smooth_of_nonempty_smoothLocus
    have : Smooth (ak ≫ Ck.X.hom) := by
      change Smooth (ak ≫ pullback.snd C.X.hom bk)
      rw [pullback.lift_snd, Category.comp_id]
      infer_instance
    let s : Spec (CommRingCat.of (IsLocalRing.ResidueField R)) ⟶ pullback X.hom bk :=
      pullback.lift (bk ≫ x.left) (𝟙 _) (by rw [Category.assoc, Over.w x]; simp)
    obtain ⟨pt⟩ : Nonempty (pullback X.hom bk : Scheme.{u}) := ⟨s (IsLocalRing.closedPoint _)⟩
    refine ⟨ak pt, ?_⟩
    rw [SetLike.mem_coe, ← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq,
      Scheme.Hom.smoothLocus_eq_top]
    trivial
  have : Smooth (pullback.snd C.X.hom bk) := hsmk
  exact Langlands.AlgebraicGeometry.smooth_of_generic_special_fibers R K C.X.hom

variable [HenselianLocalRing R]

/-- **Closed-immersion criterion, scheme form.** Let `R` be a Henselian discrete valuation
ring with algebraically closed residue field and fraction field `K`. Let `X` be a smooth affine
scheme over `Spec R`, `C` a flat affine group scheme locally of finite type over `Spec R`, and
`a : X ⟶ C`, `c : C ⟶ N` morphisms over `Spec R` with `c` a closed immersion. If `a ≫ c` is an
immersion, the base change of `a` to `Spec K` is an isomorphism and every `R`-point of `C`
lifts through `a`, then `a` is an isomorphism and `C` is smooth over `Spec R`. -/
theorem isIso_and_smooth_of_isImmersion_comp {X : Over (Spec (CommRingCat.of R))}
    [IsAffine X.left] [Smooth X.hom] {C : GroupScheme (Spec (CommRingCat.of R))}
    [IsAffine C.X.left] [Flat C.X.hom] [LocallyOfFiniteType C.X.hom]
    {N : Over (Spec (CommRingCat.of R))} (a : X ⟶ C.X) (c : C.X ⟶ N)
    [IsClosedImmersion c.left] [IsImmersion (a ≫ c).left]
    (haK : IsIso ((Over.pullback (Spec.algebraMap R K)).map a))
    (hpts : ∀ y : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ C.X, ∃ x, x ≫ a = y) :
    IsIso a ∧ Smooth C.X.hom := by
  have : IsOpenImmersion a.left := isOpenImmersion_of_isImmersion_comp a c haK
  obtain ⟨x, -⟩ := hpts η[C.X]
  have : Smooth C.X.hom := smooth_of_isOpenImmersion_of_isIso_pullback a haK x
  refine ⟨?_, this⟩
  exact IntegralModel.IntegralPointIsoCriterion.isIso_of_isIso_baseChange_of_forall_exists_comp_eq
    (K := K) a haK hpts

end General

namespace IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G H : GroupScheme (Spec (CommRingCat.of K))}

/-- The generic compatibility square of a model morphism, with the inverse identifications. -/
theorem Hom.genericIso_inv_comp {M : IntegralModel R K H} {N : IntegralModel R K G}
    {j : H ⟶ G} (φ : M.Hom N j) :
    M.genericIso.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R K)).map φ.hom =
      j ≫ N.genericIso.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, φ.generic_comm]

/-- A model morphism extending `j` factors through every flat model of the same generic group
that maps to the target by a closed immersion extending `j`. -/
theorem Hom.exists_comp_eq_of_isClosedImmersion {C M : IntegralModel R K H}
    {N : IntegralModel R K G} {j : H ⟶ G} (c : C.Hom N j)
    [IsClosedImmersion c.hom.hom.hom.left] (φ : M.Hom N j) :
    ∃ ψ : M.Hom C (𝟙 H), ψ.hom ≫ c.hom = φ.hom := by
  let b := Spec.algebraMap R K
  have : IsSchemeTheoreticallyDominant b := isSchemeTheoreticallyDominant_specAlgebraMap R K
  let p := baseChangePointsEquiv b M.group H.X M.genericIso.inv.hom.hom
  let h := baseChangePointsEquiv b C.group H.X C.genericIso.inv.hom.hom
  have : IsIso M.genericIso.inv.hom.hom.left :=
    (Over.forget _).map_isIso ((Grp.forget _).map M.genericIso.inv)
  have : IsSchemeTheoreticallyDominant p.left := by
    rw [baseChangePointsEquiv_left]
    infer_instance
  have he : p ≫ φ.hom.hom.hom = h ≫ c.hom.hom.hom := by
    rw [← baseChangePointsEquiv_comp, ← baseChangePointsEquiv_comp, ← Grp.comp_hom_hom,
      ← Grp.comp_hom_hom, φ.genericIso_inv_comp, c.genericIso_inv_comp]
  obtain ⟨a, ha⟩ := exists_over_factor_of_schematic_precomp c.hom.hom.hom p φ.hom.hom.hom h he
  have : Mono c.hom.hom.hom := Over.mono_of_mono_left _
  have : IsMonHom (a ≫ c.hom.hom.hom) := by
    rw [ha]
    infer_instance
  have : IsMonHom a := SchematicClosureConstruction.isMonHom_of_comp_mono a c.hom.hom.hom
  let ψhom : M.group ⟶ C.group := Grp.homMk a
  have hψc : ψhom ≫ c.hom = φ.hom := by
    apply Grp.hom_ext
    rw [Grp.comp_hom_hom]
    exact ha
  have hmono : Mono ((GroupScheme.baseChange b).map c.hom).hom.hom := by
    change Mono ((Over.pullback b).map c.hom.hom.hom)
    infer_instance
  have hbc : (GroupScheme.baseChange b).map ψhom = M.genericIso.hom ≫ C.genericIso.inv := by
    apply Grp.hom_ext
    apply (cancel_mono ((GroupScheme.baseChange b).map c.hom).hom.hom).mp
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, ← Functor.map_comp, hψc, Category.assoc,
      c.genericIso_inv_comp, ← (Iso.inv_comp_eq _).mp φ.genericIso_inv_comp]
  refine ⟨⟨ψhom, ?_⟩, hψc⟩
  rw [hbc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsAlgClosed (IsLocalRing.ResidueField R)]

/-- **Kaletha–Prasad Lemma 8.5.5, single-factor form.** Let `R` be a Henselian discrete
valuation ring with algebraically closed residue field and fraction field `K`, let `j : H ⟶ G`
be a closed immersion of `K`-groups, and let `φ : M ⟶ N` be a morphism of integral models
extending `j` with `M` smooth. If `φ` is an immersion and every integral point of `N` lying in
`H(K)` is an integral point of `M`, then `φ` is a closed immersion. The lemma of the source
assumes instead that the product morphism of several such factors is an open immersion; its
proof uses that hypothesis only to make each factor an immersion. -/
theorem Hom.isClosedImmersion_of_isImmersion {M : IntegralModel R K H}
    {N : IntegralModel R K G} {j : H ⟶ G} [IsClosedImmersion j.hom.hom.left]
    (hM : M.IsSmooth) (φ : M.Hom N j) [IsImmersion φ.hom.hom.hom.left]
    (hpts : N.integralPoints.comap (rationalPoints.map j) ≤ M.integralPoints) :
    IsClosedImmersion φ.hom.hom.hom.left := by
  have : Smooth M.group.X.hom := hM
  let b := Spec.algebraMap R K
  let C := SchematicClosureConstruction.closureModel N j
  let c := SchematicClosureConstruction.closureModelHom N j
  have hc : IsClosedSubgroup c.hom :=
    (SchematicClosureConstruction.closureModelHom_isSchematicClosure N j).1
  have : IsClosedImmersion c.hom.hom.hom.left := hc
  obtain ⟨ψ, hψ⟩ := Hom.exists_comp_eq_of_isClosedImmersion c φ
  let a := ψ.hom.hom.hom
  have hac : a ≫ c.hom.hom.hom = φ.hom.hom.hom := by
    rw [← Grp.comp_hom_hom, hψ]
  -- The generic fibre of `a` is an isomorphism.
  have hbcψ : IsIso ((GroupScheme.baseChange b).map ψ.hom) := by
    have h := ψ.generic_comm
    rw [Category.comp_id, ← Iso.eq_comp_inv] at h
    rw [h]
    infer_instance
  have haK : IsIso ((Over.pullback b).map a) :=
    (Grp.forget _).map_isIso ((GroupScheme.baseChange b).map ψ.hom)
  have : IsImmersion (a ≫ c.hom.hom.hom).left := by
    rw [hac]
    infer_instance
  have : IsAffine C.group.X.left := isAffine_of_isAffineHom C.group.X.hom
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  -- Every integral point of the closure lifts to `M`.
  have hlift : ∀ y : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ C.group.X, ∃ x, x ≫ a = y := by
    intro y
    have hy : C.integralPointMap y ∈ M.integralPoints := by
      apply hpts
      rw [← c.integralPoints_eq_comap hc]
      exact ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    change rationalPoints.map ψ.hom x = y
    apply C.integralPointMap_injective
    rw [ψ.integralPointMap_naturality, hx, rationalPoints.map_apply, Grp.id_hom_hom,
      Category.comp_id]
  have : IsIso a := (isIso_and_smooth_of_isImmersion_comp a c.hom.hom.hom haK hlift).1
  have : IsIso a.left := (Over.forget _).map_isIso a
  rw [← hac, Over.comp_left]
  infer_instance

/-- **Kaletha–Prasad Lemma 8.5.5, product form.** Let `R` be a Henselian discrete valuation
ring with algebraically closed residue field. Let `M i` be smooth integral models of `K`-groups
`H i`, with model morphisms `φ i : M i ⟶ N` extending closed immersions `j i : H i ⟶ G`, such
that the ordered multiplication `∏ M i ⟶ N` is an open immersion and every integral point of
`N` lying in `(H i)(K)` is an integral point of `M i`. Then each `φ i` is a closed immersion.
Unlike in the source, the target model `N` is not assumed smooth. -/
theorem Hom.isClosedImmersion_of_isOpenImmersion_orderedMultiplication {n : ℕ}
    {Hs : Fin n → GroupScheme (Spec (CommRingCat.of K))} {M : ∀ i, IntegralModel R K (Hs i)}
    {N : IntegralModel R K G} {j : ∀ i, Hs i ⟶ G} [∀ i, IsClosedImmersion (j i).hom.hom.left]
    (hM : ∀ i, (M i).IsSmooth) (φ : ∀ i, (M i).Hom N (j i))
    [IsOpenImmersion (RelativeRoot.orderedMultiplication fun i => (φ i).hom).left]
    (hpts : ∀ i, N.integralPoints.comap (rationalPoints.map (j i)) ≤ (M i).integralPoints)
    (i : Fin n) : IsClosedImmersion (φ i).hom.hom.hom.left := by
  have : IsImmersion (φ i).hom.hom.hom.left := by
    rw [← factorInsertion_orderedMultiplication (fun r => (M r).group) (fun r => (φ r).hom) i,
      Over.comp_left]
    infer_instance
  exact (φ i).isClosedImmersion_of_isImmersion (hM i) (hpts i)

end IntegralModel

end Langlands.GroupScheme
