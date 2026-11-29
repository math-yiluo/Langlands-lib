import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.SpecialCovers
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut
import Langlands.Correspondence.Laumon.GmConstantSheaves

/-!
# Covers of `𝔾_m` pulled back from the ground field

For a finite field `k`, the pullbacks to `𝔾_m` of finite étale `k`-schemes are special covers
(`specialCover`), so that the special cover kernel is contained in the geometric fundamental
group (`coverKernel_specialCover_le_gmGeometricSubgroup`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Scheme.FiniteEtale

namespace Langlands.Henniart.Laumon

section Points

variable {R M : CommRingCat.{u}} {X : Scheme.{u}}

/-- A morphism `z : Spec M ⟶ X` to a scheme finite over `Spec R`, lying over `Spec φ`, is
unchanged by precomposition with `Spec τ` for a ring endomorphism `τ` of `M` fixing the elements
integral over `R`: the global sections of `X` are integral over `R`, and `X` is affine. -/
theorem specMap_comp_eq_of_isFinite (p : X ⟶ Spec R) [IsFinite p] (φ : R ⟶ M)
    (z : Spec M ⟶ X) (hz : z ≫ p = Spec.map φ) (τ : M ⟶ M)
    (hτ : ∀ a : M, φ.hom.IsIntegralElem a → τ a = a) : Spec.map τ ≫ z = z := by
  have : IsAffine X := isAffine_of_isAffineHom p
  refine ext_of_isAffine ?_
  ext a
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso M).hom).1
  have hnat : ∀ b, (Scheme.ΓSpecIso M).hom ((Spec.map τ).appTop b) =
      τ ((Scheme.ΓSpecIso M).hom b) := fun b =>
    congrArg (fun f => f.hom b) (Scheme.ΓSpecIso_naturality τ)
  rw [hnat]
  let ψ : Γ(X, ⊤) →+* M := (Scheme.ΓSpecIso M).hom.hom.comp z.appTop.hom
  have hψ : ψ.comp p.appTop.hom = φ.hom.comp (Scheme.ΓSpecIso R).hom.hom := by
    ext x
    have h := congrArg (fun f => ((Scheme.ΓSpecIso M).hom.hom (f.hom x))) (congrArg Scheme.Hom.appTop hz)
    have h' := congrArg (fun f => f.hom x) (Scheme.ΓSpecIso_naturality φ)
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h h'
    exact h.trans h'
  have hint : φ.hom.IsIntegralElem (ψ a) := by
    have h1 := ((Scheme.Hom.finite_appTop p).to_isIntegral a).map ψ
    rw [hψ] at h1
    exact h1.of_comp
  exact hτ _ hint

end Points

section Fibers

variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {f : X ⟶ Y}
  {t : Spec (.of Ω) ⟶ X}

/-- An automorphism of the fibre functor at `t` acting trivially on the fibres of all base
changes along `f` has trivial image in `π₁(Y, t ≫ f)`. -/
theorem pullbackPathHom_eq_one_of_smul_eq {g : Aut (fiber t)}
    (hg : ∀ (Q : Y.FiniteEtale) (x : (fiber t).obj ((pullback f).obj Q)), g • x = x) :
    pullbackPathHom f t g = 1 := by
  refine Aut.ext (Iso.ext (NatTrans.ext (funext fun Q => ?_)))
  ext x
  have h := hg Q ((pullbackFiberIso f t).inv.app Q x)
  rw [PreGaloisCategory.mulAction_def] at h
  change (pullbackFiberIso f t).hom.app Q
    (g.asIso.hom.app ((pullback f).obj Q) ((pullbackFiberIso f t).inv.app Q x)) = x
  rw [h]
  exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
    ((pullbackFiberIso f t).inv_hom_id_app Q)) x

/-- An automorphism of the fibre functor at `t` with trivial image in `π₁(Y, t ≫ f)` acts
trivially on the fibres of all base changes along `f`. -/
theorem smul_eq_of_pullbackPathHom_eq_one {g : Aut (fiber t)} (hg : pullbackPathHom f t g = 1)
    (Q : Y.FiniteEtale) (x : (fiber t).obj ((pullback f).obj Q)) : g • x = x := by
  rw [PreGaloisCategory.mulAction_def]
  have h : (pullbackFiberIso f t).hom.app Q
      (g.asIso.hom.app ((pullback f).obj Q)
        ((pullbackFiberIso f t).inv.app Q ((pullbackFiberIso f t).hom.app Q x))) =
      (pullbackFiberIso f t).hom.app Q x :=
    congrArg (fun a : Aut (fiber (t ≫ f)) => a.asIso.hom.app Q ((pullbackFiberIso f t).hom.app Q x))
      hg
  have hx : (pullbackFiberIso f t).inv.app Q ((pullbackFiberIso f t).hom.app Q x) = x :=
    congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
      ((pullbackFiberIso f t).hom_inv_id_app Q)) x
  rw [hx] at h
  exact (ConcreteCategory.bijective_of_isIso ((pullbackFiberIso f t).hom.app Q)).1 h

end Fibers

section FieldPoints

variable {k K Ω : Type u} [Field k] [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (c : k →+* K)

/-- Let `c : k → K` be a map of fields with `k` perfect and `Ω` a separable closure of `K`. An
element of `Ω̄` integral over `k` lies in `Ω`, since it is separable over `k`; the extension to
`Ω̄` of an automorphism of `Ω` fixing the elements of `Ω` integral over `k` therefore fixes it. -/
theorem fieldGaloisLift_eq_of_isIntegralElem [PerfectField k] (σ : Gal(Ω/K))
    (hσ : ∀ x : Ω, ((algebraMap K Ω).comp c).IsIntegralElem x → σ x = x)
    (a : AlgebraicClosure Ω)
    (ha : ((algebraMap Ω (AlgebraicClosure Ω)).comp ((algebraMap K Ω).comp c)).IsIntegralElem a) :
    fieldGaloisLift K Ω σ a = a := by
  let _ : Algebra k Ω := ((algebraMap K Ω).comp c).toAlgebra
  let _ : Algebra k (AlgebraicClosure Ω) :=
    ((algebraMap Ω (AlgebraicClosure Ω)).comp (algebraMap k Ω)).toAlgebra
  have ha' : IsIntegral k a := ha
  have hsep : (minpoly k a).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible ha')
  have hroot : Polynomial.aeval a ((minpoly k a).map (algebraMap k Ω)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact minpoly.aeval k a
  have hsepΩ : (minpoly Ω a).Separable := (hsep.map).of_dvd (minpoly.dvd _ _ hroot)
  have hintΩ : IsIntegral Ω a := Algebra.IsIntegral.isIntegral a
  have _ : IsSepClosed Ω := IsSepClosure.sep_closed K
  obtain ⟨a', rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsSepClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hintΩ) hsepΩ)
  have hint' : ((algebraMap K Ω).comp c).IsIntegralElem a' := by
    refine ⟨minpoly k _, minpoly.monic ha', ?_⟩
    apply (algebraMap Ω (AlgebraicClosure Ω)).injective
    rw [Polynomial.hom_eval₂, map_zero]
    exact minpoly.aeval k _
  rw [fieldGaloisLift_algebraMap, hσ a' hint']

/-- Let `f : Spec K ⟶ Y` and `g : Y ⟶ Spec k` compose to `Spec c`. A geometric point
`z : Spec Ω̄ ⟶ P ×_k Y` over `fieldGeometricPoint K Ω ≫ f` of the base change of a finite étale
`k`-scheme `P` is fixed by the extension to `Ω̄` of an automorphism of `Ω` fixing the elements of
`Ω` integral over `k`. -/
theorem specMap_comp_eq_of_pullback [PerfectField k] {Y : Scheme.{u}} (f : Spec (.of K) ⟶ Y)
    (g : Y ⟶ Spec (.of k)) (hfg : f ≫ g = Spec.map (CommRingCat.ofHom c))
    (Q : (Spec (.of k)).FiniteEtale) (σ : Gal(Ω/K))
    (hσ : ∀ x : Ω, ((algebraMap K Ω).comp c).IsIntegralElem x → σ x = x)
    (z : Spec (.of (AlgebraicClosure Ω)) ⟶ Limits.pullback Q.obj.hom g)
    (hz : z ≫ Limits.pullback.snd Q.obj.hom g = fieldGeometricPoint K Ω ≫ f) :
    Spec.map (CommRingCat.ofHom (fieldGaloisLift K Ω σ :
      AlgebraicClosure Ω →+* AlgebraicClosure Ω)) ≫ z = z := by
  have hs : Spec.map (CommRingCat.ofHom (fieldGaloisLift K Ω σ :
      AlgebraicClosure Ω →+* AlgebraicClosure Ω)) ≫ fieldGeometricPoint K Ω =
      fieldGeometricPoint K Ω := by
    rw [fieldGeometricPoint_eq_specAlgebraMap, Scheme.specAlgebraMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    exact (fieldGaloisLift K Ω σ).commutes x
  have : IsFinite Q.obj.hom := Q.property
  apply Limits.pullback.hom_ext
  · rw [Category.assoc]
    refine specMap_comp_eq_of_isFinite Q.obj.hom (CommRingCat.ofHom
      ((algebraMap Ω (AlgebraicClosure Ω)).comp ((algebraMap K Ω).comp c))) _ ?_ _
      (fun a ha => fieldGaloisLift_eq_of_isIntegralElem c σ hσ a ha)
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hz, Category.assoc, hfg,
      ← specAlgebraMap_comp_specAlgebraMap_eq_fieldGeometricPoint, Scheme.specAlgebraMap,
      Scheme.specAlgebraMap, Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  · rw [Category.assoc, hz, ← Category.assoc, hs]

end FieldPoints

section Constants

variable (k : Type u) [Field k]

/-- The pullback to `𝔾_m` of a finite étale `k`-scheme is tame at every end: the extension to
`Ω̄` of an automorphism fixing the constants fixes every point of a finite `k`-scheme, and the
wild inertia fixes the constants. -/
theorem isTameCoverAt_pullback_gmStructure [Finite k] (e : FourierEnd)
    (Q : (Spec (.of k)).FiniteEtale) :
    IsTameCoverAt k e ((pullback (gmStructure k)).obj Q) := by
  intro σ hσ x
  have hσ' : ∀ c ∈ endConstants k, σ c = c := fun c hc =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ c
      (IntermediateField.subset_adjoin _ _ (Or.inl hc))
  rw [PreGaloisCategory.mulAction_def]
  apply Scheme.FiniteEtale.fiber_ext
  refine (pullbackPathIso_hom_app_left (puncturedEndToGm k e)
    (fieldGaloisToAut (endField k) (endGenericClosure k) σ).asIso _ x).trans ?_
  rw [fieldGaloisToAut_hom_app_left, pullbackFiberIso_inv_app_left]
  refine (Category.assoc _ _ _).trans ((congrArg (fun m => Spec.map _ ≫ m)
    (Limits.pullback.lift_fst _ _ _)).trans ?_)
  exact specMap_comp_eq_of_pullback ((endRing k).subtype.comp (endConstantHom k))
    (puncturedEndToGm k e) (gmStructure k) (puncturedEndToGm_comp_gmStructure k e) Q σ
    (fun y hy => hσ' y (by
      let _ := endClosureConstantAlgebra k
      exact mem_algebraicClosure_iff.mpr (IsIntegral.isAlgebraic hy)))
    x.left (Scheme.FiniteEtale.fiber_left_comp _ x)

/-- The pullback to `𝔾_m` of a finite étale `k`-scheme is special relative to every end: it is
tame at the opposite end, and its geometric monodromy group is trivial. -/
theorem specialCover_pullback_gmStructure [Finite k] (e : FourierEnd)
    (Q : (Spec (.of k)).FiniteEtale) :
    specialCover k e ((pullback (gmStructure k)).obj Q) := by
  refine ⟨isTameCoverAt_pullback_gmStructure k e.opposite Q, ?_⟩
  have h1 : ∀ x ∈ gmGeometricMonodromyGroup k (gmEndPoint k e) ((pullback (gmStructure k)).obj Q),
      x = 1 := by
    rintro _ ⟨g, hg, rfl⟩
    ext y
    exact smul_eq_of_pullbackPathHom_eq_one (MonoidHom.mem_ker.mp hg) Q y
  have _ : Subsingleton (gmGeometricMonodromyGroup k (gmEndPoint k e)
      ((pullback (gmStructure k)).obj Q)) :=
    ⟨fun a b => Subtype.ext ((h1 a a.2).trans (h1 b b.2).symm)⟩
  exact ⟨fun P P' => Sylow.ext (Subsingleton.elim _ _)⟩

/-- **Special covers and the geometric fundamental group.** The kernel of the quotient of
`π₁(𝔾_m)` classifying the special covers is contained in the geometric fundamental group: the
pullbacks of the finite étale `k`-schemes are special. -/
theorem coverKernel_specialCover_le_gmGeometricSubgroup [Finite k] (e : FourierEnd) :
    coverKernel (gmEndPoint k e) (specialCover k e) ≤ gmGeometricSubgroup k (gmEndPoint k e) :=
  fun _ hg => MonoidHom.mem_ker.mpr (pullbackPathHom_eq_one_of_smul_eq fun Q x =>
    hg _ (specialCover_pullback_gmStructure k e Q) x)

end Constants

end Langlands.Henniart.Laumon
