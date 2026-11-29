import WeilConjectures.AlgebraicGeometry.Sites.SupportDimension
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Jacobson.Ring
import WeilConjectures.AlgebraicGeometry.StrictHenselizationLimit
import WeilConjectures.PointCount

/-! # Fibres of morphisms that drop the generic transcendence degree -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace Langlands.AlgebraicGeometry

namespace FiberGeneralization

/-- In a Noetherian quasi-sober space, a closed point without proper generizations is open. -/
theorem isOpen_singleton_of_isClosed_of_forall_specializes {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] [QuasiSober X] {x : X}
    (hx : IsClosed ({x} : Set X)) (h : ∀ y, y ⤳ x → y = x) : IsOpen ({x} : Set X) := by
  have hC := irreducibleComponent_mem_irreducibleComponents x
  have hg := (isIrreducible_irreducibleComponent (x := x)).isGenericPoint_genericPoint
    isClosed_irreducibleComponent
  have hgx := hg.specializes (mem_irreducibleComponent (x := x))
  have heq : irreducibleComponent x = {x} := by
    rw [← hg.def, h _ hgx, hx.closure_eq]
  obtain ⟨o, ho, ⟨y, hy⟩, hsub⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hC
  rw [heq] at hsub
  have hyx : y = x := hsub hy
  have : o = {x} :=
    Set.Subset.antisymm hsub (by rw [Set.singleton_subset_iff, ← hyx]; exact hy)
  rwa [← this]

/-- A morphism locally of finite type is quasi-finite at a closed point which has no proper
generization in its fibre. -/
theorem quasiFiniteAt_of_forall_specializes {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] {x : X} (hx : IsClosed ({x} : Set X))
    (h : ∀ y : X, y ⤳ x → f y = f x → y = x) : f.QuasiFiniteAt x := by
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback f _) inferInstance
  have : IsLocallyNoetherian (f.fiber (f x)) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (f x))
  have hinj : Function.Injective (f.fiberι (f x)) := (f.fiberι (f x)).isEmbedding.injective
  have hpre : (f.fiberι (f x)) ⁻¹' {x} = {f.asFiber x} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      apply hinj
      rw [hz, f.fiberι_asFiber]
    · rintro rfl
      exact f.fiberι_asFiber x
  have hx'c : IsClosed ({f.asFiber x} : Set (f.fiber (f x))) := by
    rw [← hpre]
    exact hx.preimage (f.fiberι (f x)).continuous
  have hgen : ∀ z : f.fiber (f x), z ⤳ f.asFiber x → z = f.asFiber x := by
    intro z hz
    apply hinj
    rw [f.fiberι_asFiber]
    apply h
    · have := hz.map (f.fiberι (f x)).continuous
      rwa [f.fiberι_asFiber] at this
    · have := (f.fiberHomeo (f x) z).2
      rwa [Scheme.Hom.fiberHomeo_apply] at this
  obtain ⟨_, ⟨(V : (f.fiber (f x)).Opens), hV, rfl⟩, hxV, -⟩ :=
    (f.fiber (f x)).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f.asFiber x)) isOpen_univ
  have : IsAffine V := hV
  have : IsNoetherianRing Γ(f.fiber (f x), V) :=
    IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : TopologicalSpace.NoetherianSpace V := noetherianSpace_of_isAffineOpen V hV
  have hxV' : f.asFiber x ∈ Set.range V.ι := (Scheme.Opens.range_ι V) ▸ hxV
  obtain ⟨xV, hxVx⟩ := hxV'
  have hVinj : Function.Injective V.ι := V.ι.isOpenEmbedding.injective
  have hc : IsClosed ({xV} : Set V.toScheme) := by
    have : V.ι ⁻¹' {f.asFiber x} = {xV} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [← hxVx, hVinj.eq_iff]
    rw [← this]
    exact hx'c.preimage V.ι.continuous
  have hg : ∀ z : V.toScheme, z ⤳ xV → z = xV := by
    intro z hz
    apply hVinj
    rw [hxVx]
    apply hgen
    have := hz.map V.ι.continuous
    rwa [hxVx] at this
  have hopen := isOpen_singleton_of_isClosed_of_forall_specializes hc hg
  have himg : V.ι '' {xV} = {f.asFiber x} := by rw [Set.image_singleton, hxVx]
  rw [← himg]
  exact V.ι.isOpenEmbedding.isOpenMap _ hopen

/-- At a point where a morphism locally of finite type is quasi-finite, the residue field
extension is finite. -/
theorem finite_residueFieldMap_of_quasiFiniteAt {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] {x : X} (hx : f.QuasiFiniteAt x) :
    (f.residueFieldMap x).hom.Finite := by
  have ho := Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp hx
  have : IsImmersion (f.asFiberHom x) :=
    { isLocallyClosed_range := by
        rw [Scheme.Hom.range_asFiberHom]
        exact ho.isLocallyClosed }
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback f _) inferInstance
  have : LocallyOfFiniteType (Spec.map (f.residueFieldMap x)) := by
    rw [← f.asFiberHom_fiberToSpecResidueField]
    infer_instance
  have hft : (f.residueFieldMap x).hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  exact RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hft

/-- A morphism with finite residue field extension at `x` preserves the transcendence degree of
the residue field over the ground field. -/
theorem residueFieldTrdeg_comp_eq_of_finite {K : Type u} [Field K] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of K)) (f : X ⟶ Y) (x : X) (hfin : (f.residueFieldMap x).hom.Finite) :
    Scheme.residueFieldTrdeg (f ≫ q) x = Scheme.residueFieldTrdeg q (f x) := by
  let := (q.residueFieldAlgebraMap (f x)).toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  let := ((f ≫ q).residueFieldAlgebraMap x).toAlgebra
  have : IsScalarTower K (Y.residueField (f x)) (X.residueField x) :=
    .of_algebraMap_eq' (Scheme.Hom.residueFieldAlgebraMap_comp f q x)
  have : Module.Finite (Y.residueField (f x)) (X.residueField x) := hfin
  have : Algebra.IsAlgebraic (Y.residueField (f x)) (X.residueField x) := inferInstance
  have h1 : Scheme.residueFieldTrdeg (f ≫ q) x = Algebra.trdeg K (X.residueField x) := by
    rw [Scheme.residueFieldTrdeg, Scheme.residueFieldHomOfOver_eq_residueFieldAlgebraMap]
  have h2 : Scheme.residueFieldTrdeg q (f x) = Algebra.trdeg K (Y.residueField (f x)) := by
    rw [Scheme.residueFieldTrdeg, Scheme.residueFieldHomOfOver_eq_residueFieldAlgebraMap]
  have h0 : Algebra.trdeg (Y.residueField (f x)) (X.residueField x) = 0 := trdeg_eq_zero
  rw [h1, h2, ← trdeg_add_eq K (Y.residueField (f x)) (A := X.residueField x), h0, add_zero]

/-- If a morphism of schemes locally of finite type over a field strictly lowers the
transcendence degree of the generic residue field, then every closed point has a proper
generization in its fibre. -/
theorem exists_specializes_fiber_of_residueFieldTrdeg_lt {K : Type u} [Field K]
    {U Z : Scheme.{u}} [IrreducibleSpace U] (p : U ⟶ Spec (.of K)) (q : Z ⟶ Spec (.of K))
    (a : U ⟶ Z) (ha : a ≫ q = p) [LocallyOfFiniteType p] (x : U)
    (hx : IsClosed ({x} : Set U))
    (h : Scheme.residueFieldTrdeg q (a (genericPoint U)) <
      Scheme.residueFieldTrdeg p (genericPoint U)) :
    ∃ y : U, y ≠ x ∧ y ⤳ x ∧ a y = a x := by
  by_contra hne
  push Not at hne
  have : LocallyOfFiniteType (a ≫ q) := ha ▸ inferInstance
  have : LocallyOfFiniteType a := locallyOfFiniteType_of_comp a q
  have hqf : a.QuasiFiniteAt x :=
    quasiFiniteAt_of_forall_specializes a hx fun y hy hay => by
      by_contra hyx
      exact hne y hyx hy hay
  have hη : a.QuasiFiniteAt (genericPoint U) :=
    ((genericPoint_spec U).mem_open_set_iff a.isOpen_quasiFiniteAt).mpr ⟨x, trivial, hqf⟩
  have heq := residueFieldTrdeg_comp_eq_of_finite q a (genericPoint U)
    (finite_residueFieldMap_of_quasiFiniteAt a hη)
  rw [ha] at heq
  rw [heq] at h
  exact lt_irrefl _ h

end FiberGeneralization

/-- A morphism of schemes over a field, with irreducible source locally of finite type, that
strictly lowers the transcendence degree of the generic residue field gives every closed point
of the source a proper generization in its fibre. -/
def ResidueFieldTrdegFiberGeneralizationStatement : Prop :=
  ∀ (K : Type u) [Field K] (U Z : Scheme.{u}) [IrreducibleSpace U]
    (p : U ⟶ Spec (.of K)) (q : Z ⟶ Spec (.of K)) (a : U ⟶ Z),
    a ≫ q = p → LocallyOfFiniteType p → ∀ x : U, IsClosed ({x} : Set U) →
      Scheme.residueFieldTrdeg q (a (genericPoint U)) <
        Scheme.residueFieldTrdeg p (genericPoint U) →
      ∃ y : U, y ≠ x ∧ y ⤳ x ∧ a y = a x

/-- The proposition `ResidueFieldTrdegFiberGeneralizationStatement` holds. -/
theorem residueFieldTrdegFiberGeneralization :
    ResidueFieldTrdegFiberGeneralizationStatement.{u} := by
  intro K _ U Z _ p q a ha hp x hx h
  exact FiberGeneralization.exists_specializes_fiber_of_residueFieldTrdeg_lt p q a ha x hx h

end Langlands.AlgebraicGeometry
