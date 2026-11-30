import Langlands.GroupScheme.SymmetricTranslation
import Langlands.GroupScheme.FieldSymmetricTranslationPower
import Langlands.AlgebraicGeometry.Picard.CartierComplementTranslationAmple
import Langlands.AlgebraicGeometry.Picard.DenseAffineCartierComplement
import Langlands.AlgebraicGeometry.NormalCodimensionOneAffineNeighbourhood
import Langlands.AlgebraicGeometry.SmoothDvrFibreGenericPoints
import Langlands.AlgebraicGeometry.SmoothDvrPointedIntegralFibreOpen
import Langlands.AlgebraicGeometry.LocalDomainIntegralComponents
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.CommutativeAlgebra.RegularLocalFactorialProof
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Smooth_isRegularLocalRing_stalk
import Langlands.AlgebraicGeometry.Picard.AlgebraicExtensionAmpleExistenceSpreadingProof
import Langlands.AlgebraicGeometry.Picard.FiniteFieldExtensionAmpleExistenceDescentProof

/-! # Ample line bundles on smooth group schemes over fields -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Scheme.Modules Langlands.SchemeModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.GroupScheme

/-- A smooth, separated and quasi-compact group scheme over a separably closed field
carries an ample line bundle: the line bundle of the reduced complement of a dense affine
open. -/
theorem exists_isAmple_of_smooth_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [Smooth G.X.hom] [IsSeparated G.X.hom]
    [QuasiCompact G.X.hom] :
    ∃ L : LineBundle G.X.left, L.IsAmple := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsNoetherian G.X.left := {}
  have : G.X.left.IsSeparated := ⟨by rw [← terminal.comp_from G.X.hom]; infer_instance⟩
  let S := Spec (CommRingCat.of k)
  have : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Finite S := Finite.of_subsingleton
  have hreg (x : G.X.left) : IsRegularLocalRing (G.X.left.presheaf.stalk x) :=
    Smooth.isRegularLocalRing_stalkFLT (f := G.X.hom) x
  have hdom (x : G.X.left) : IsDomain (G.X.left.presheaf.stalk x) := by
    have := hreg x
    exact IsRegularLocalRing.isDomainFLT _
  have hufd (x : G.X.left) : UniqueFactorizationMonoid (G.X.left.presheaf.stalk x) :=
    Langlands.CommutativeAlgebra.regularLocalFactorial _ (hreg x)
  have hnorm (x : G.X.left) : IsDomain (G.X.left.presheaf.stalk x) ∧
      IsIntegrallyClosed (G.X.left.presheaf.stalk x) := by
    have := hdom x
    have := hufd x
    exact ⟨inferInstance, UniqueFactorizationMonoid.instIsIntegrallyClosed⟩
  -- A dense affine open.
  have hdim : ∀ x ∈ fibreGenericPoints G.X.hom,
      ringKrullDim (G.X.left.presheaf.stalk x) ≤ 1 := by
    intro x hx
    obtain ⟨s, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
    have hgeneric : G.X.hom.fiberι s z ∈ genericPoints G.X.left := by
      apply GenericPointAvoidance.mem_genericPoints_iff.mpr
      intro y hy
      exact SmoothDvrFibreGenericPoints.noProperGenerization_in_fibre G.X.hom s z hz y hy
        (Subsingleton.elim _ _)
    have : ∀ y : G.X.left, _root_.IsReduced (G.X.left.presheaf.stalk y) := fun y ↦ by
      have := hdom y
      infer_instance
    have : IsReduced G.X.left := isReduced_of_isReduced_stalk G.X.left
    rw [ringKrullDim_eq_zero_of_isField
      (isField_stalk_of_closure_mem_irreducibleComponents G.X.left _ hgeneric)]
    exact zero_le_one
  obtain ⟨U, hUa, hUE⟩ := normalCodimensionOneAffineNeighbourhood G.X.hom hnorm
    (fibreGenericPoints G.X.hom) (finite_fibreGenericPoints G.X.hom) hdim
  have hUd : FibreGenerizationDense G.X.hom (U : Set G.X.left) :=
    (fibreGenericPoints_subset_iff G.X.hom _).mp hUE
  have hdense : Dense (U : Set G.X.left) := by
    intro x
    obtain ⟨y, hy, _, hyx⟩ := hUd x
    exact closure_mono (Set.singleton_subset_iff.mpr hy) hyx.mem_closure
  -- The reduced complement is an effective Cartier divisor.
  let E : Closeds G.X.left := ⟨(U : Set G.X.left)ᶜ, U.isOpen.isClosed_compl⟩
  have hCart : IsEffectiveCartierIdeal (Scheme.IdealSheafData.vanishingIdeal E) :=
    denseAffineComplement_isEffectiveCartierIdeal hdom hufd hUa hdense
  let D : EffectiveCartierDivisor G.X.left := ⟨Scheme.IdealSheafData.vanishingIdeal E, hCart⟩
  have hD : (D.ideal.support : Set G.X.left) = (U : Set G.X.left)ᶜ :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  -- An affine geometrically integral open neighbourhood of the unit.
  let e : RationalPoint k G.X := η[G.X]
  have he : e.left ≫ G.X.hom = 𝟙 S := Over.w e
  let s : S := IsLocalRing.closedPoint k
  let C : irreducibleComponents G.X.left :=
    ⟨irreducibleComponent (e.left s), irreducibleComponent_mem_irreducibleComponents _⟩
  let V := integralComponentOpen G.X.left hdom C
  have : IsIntegral V.toScheme := isIntegral_integralComponentOpen G.X.left hdom C
  have heV : e.left s ∈ V := mem_irreducibleComponent
  obtain ⟨W, hWa, hsW, hWV⟩ := exists_isAffineOpen_mem_and_subset heV
  let j : W.toScheme ⟶ V.toScheme := G.X.left.homOfLE hWV
  let f : W.toScheme ⟶ S := W.ι ≫ G.X.hom
  let e₀ := IsOpenImmersion.lift W.ι e.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim (α := ↥S) t s])
  have he₀ : e₀ ≫ W.ι = e.left := IsOpenImmersion.lift_fac ..
  have he₀f : e₀ ≫ f = 𝟙 S := by
    change e₀ ≫ W.ι ≫ G.X.hom = 𝟙 S
    rw [← Category.assoc, he₀, he]
  have : Nonempty W.toScheme := ⟨⟨e.left s, hsW⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion j
  have : Smooth f := inferInstanceAs (Smooth (W.ι ≫ G.X.hom))
  have : GeometricallyIntegral f := by
    apply geometricallyIntegral_of_smooth_connectedFibres_section f e₀ he₀f
    intro t
    have hset : f ⁻¹' {t} = Set.univ := Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
    have : ConnectedSpace (f ⁻¹' {t}) :=
      isConnected_iff_connectedSpace.mp (hset ▸ isConnected_univ)
    exact (f.fiberHomeo t).connectedSpace_iff.mpr this
  let A := Over.mk f
  have : IsSeparated A.hom := inferInstanceAs (IsSeparated (W.ι ≫ G.X.hom))
  have : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (W.ι ≫ G.X.hom))
  have : GeometricallyIntegral A.hom := inferInstanceAs (GeometricallyIntegral f)
  let i : A ⟶ G.X := Over.homMk W.ι rfl
  let eA : RationalPoint k A := Over.homMk e₀ he₀f
  have heA : eA ≫ i = η[G.X] := Over.OverMorphism.ext he₀
  -- Symmetric translates.
  have hrat : HasDenseRationalPoints k G.X := hasDenseRationalPoints_of_smooth_of_isSepClosed k G.X
  have hP : (W : Set G.X.left) ⊆
      closure (⋃ p : (Set.univ : Set (RationalPoint k G.X)), Set.range p.1.left) := by
    have hsub : (⋃ p : RationalPoint k G.X, Set.range p.left) ⊆
        ⋃ p : (Set.univ : Set (RationalPoint k G.X)), Set.range p.1.left := by
      intro y hy
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨⟨p, trivial⟩, hp⟩
    rw [(hrat.mono hsub).closure_eq]
    exact Set.subset_univ _
  refine ⟨D.lineBundle, ?_⟩
  apply EffectiveCartierDivisor.isAmple_of_symmetric_translates D hD hUa
  intro x
  obtain ⟨a, -, haW, haU, haU'⟩ := SymmetricTranslation.exists_symmetric_mulRight_of_dense G
    Set.univ W U ⟨_, hsW⟩ hP hUd x
  let a₀ := IsOpenImmersion.lift W.ι a.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim (α := ↥S) t s])
  have ha₀ : a₀ ≫ W.ι = a.left := IsOpenImmersion.lift_fac ..
  have ha₀f : a₀ ≫ f = 𝟙 S := by
    change a₀ ≫ W.ι ≫ G.X.hom = 𝟙 S
    rw [← Category.assoc, ha₀]
    exact Over.w a
  let aA : RationalPoint k A := Over.homMk a₀ ha₀f
  have haA : aA ≫ i = a := Over.OverMorphism.ext ha₀
  obtain ⟨n, hn, ⟨iso⟩⟩ :=
    exists_symmetricTranslationPower_of_field k G A G.X i eA aA heA (𝟙 G.X) D.lineBundle
  simp only [Category.id_comp, haA] at iso
  let e₁ : ((LineBundle.pullback (𝟙 G.X.left)).obj D.lineBundle).obj ≅ D.lineBundle.obj :=
    (LineBundle.forget _).mapIso ((LineBundle.pullbackId _).app D.lineBundle)
  exact ⟨(Over.forget S).mapIso (GrpObj.mulRight a), n, hn, haU, haU',
    ⟨iso ≪≫ tensorPowIso e₁ (n + n)⟩⟩

/-- For a quasi-compact and quasi-separated scheme over a field `K` and an algebraic extension
`Ω / K`, if the base change to `Ω` has an ample line bundle, then so does the base change to
some finite-dimensional intermediate field `K ⊆ E ⊆ Ω`. -/
theorem exists_isAmple_intermediateField_of_quasiCompact {K Ω : Type u} [Field K] [Field Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of K))
    [QuasiCompact p] [QuasiSeparated p]
    (hM : ∃ M : LineBundle (pullback p (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))),
      M.IsAmple) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧
      ∃ M : LineBundle (pullback p (Spec.map (CommRingCat.ofHom (algebraMap K E)))),
        M.IsAmple := by
  classical
  obtain ⟨M, hM⟩ := hM
  have := hM.1
  choose n hn s hxs haff using hM.2
  have hcover : Set.univ ⊆ ⋃ x, SetLike.coe (M.sectionOpen (s x)) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hxs x⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover _
    (fun x ↦ (M.sectionOpen (s x)).isOpen) hcover
  have hN : 0 < ∏ x ∈ T, n x := Finset.prod_pos fun x _ ↦ hn x
  have ht : ∀ x : T, ∃ t : GlobalSections (tensorPow M.obj (∏ x ∈ T, n x)),
      trivializationOpen _ t = trivializationOpen _ (s x) := fun x ↦
    exists_trivializationOpen_eq_of_dvd M hN (Finset.dvd_prod_of_mem n x.2) (s x)
  choose t ht using ht
  obtain ⟨E, L, s', hcov, haff'⟩ := exists_lineBundle_of_isLimit (baseChangeDiagram X p)
    (baseChangeCone X p) (isLimitBaseChangeCone X p) (baseChangeCone_π_app_app_injective X p)
    (baseChangeCone_π_app_surjective X p) (tensorPow M.obj (∏ x ∈ T, n x)) t
    (fun y ↦ by
      obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ y))
      exact ⟨⟨x, hx⟩, (ht ⟨x, hx⟩).symm ▸ hy⟩)
    (fun j ↦ (ht j).symm ▸ haff j)
  refine ⟨E.unop.1, E.unop.2, L, inferInstance, fun x ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcov x
  have h1 := trivializationOpen_sectionPow L (s' j) one_pos
  refine ⟨1, le_rfl, sectionPow L.obj (s' j) 1, ?_, ?_⟩
  · rw [← h1] at hj
    exact hj
  · have h2 := haff' j
    rw [← h1] at h2
    exact h2

/-- A smooth, separated and quasi-compact group scheme over a field carries an ample line
bundle. -/
theorem exists_isAmple_of_smooth (k : Type u) [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [Smooth G.X.hom] [IsSeparated G.X.hom]
    [QuasiCompact G.X.hom] :
    ∃ L : LineBundle G.X.left, L.IsAmple := by
  let Ω := SeparableClosure k
  let b := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let GΩ := (Langlands.GroupScheme.baseChange b).obj G
  have : Smooth GΩ.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom b))
  have : IsSeparated GΩ.X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom b))
  have : QuasiCompact GΩ.X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom b))
  obtain ⟨E, hE, M, hM⟩ := exists_isAmple_intermediateField_of_quasiCompact G.X.left G.X.hom
    (exists_isAmple_of_smooth_of_isSepClosed Ω GΩ)
  exact finiteFieldExtensionAmpleExistenceDescent k E G.X.left G.X.hom ⟨M, hM⟩

/-- Every smooth, separated and quasi-compact group scheme over a field carries an ample line
bundle on its underlying scheme (BLR, *Néron Models*, §6.4 Theorem 1, over a field). -/
def FieldSmoothGroupAmpleStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))),
    Smooth G.X.hom → IsSeparated G.X.hom → QuasiCompact G.X.hom →
      ∃ L : LineBundle G.X.left, L.IsAmple

/-- A smooth, separated and quasi-compact group scheme over a field carries an ample line
bundle. -/
theorem fieldSmoothGroupAmple : FieldSmoothGroupAmpleStatement.{u} := by
  intro k _ G _ _ _
  exact exists_isAmple_of_smooth k G

end Langlands.GroupScheme
