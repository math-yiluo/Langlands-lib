import Langlands.Endoscopy.Weighted.LeviCoverIndex
import Langlands.GroupScheme.SchemeActionRationalOrbit
import Langlands.GroupScheme.Reductive.CentralTorusSurjectivityProof
import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.GroupScheme.Derived.CentralIntersectionProof
import Langlands.GroupScheme.Rational.FiniteQuotientCompactness
import Langlands.GroupScheme.CentralIsogeny.Basic
import Langlands.GroupScheme.Reductive.RootKernelCenter
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.LocalField.FiniteGaloisCocyclesProof

/-! # Rational index for a Levi in the ambient simply connected cover: proof -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison

namespace LeviCoverIndexProof

/-- A subgroup has finite index as soon as some function with finite range identifies two
elements only when their right quotient lies in the subgroup. -/
theorem finiteIndex_of_fibres {Γ S : Type*} [Group Γ] (H : Subgroup Γ) (φ : Γ → S)
    (hφ : (Set.range φ).Finite) (h : ∀ x y, φ x = φ y → y * x⁻¹ ∈ H) : H.FiniteIndex := by
  have : Finite (Set.range φ) := hφ.to_subtype
  have : Finite (Γ ⧸ H) := by
    refine Finite.of_surjective
      (fun q : Set.range φ => (QuotientGroup.mk (Classical.choose q.2)⁻¹ : Γ ⧸ H)) ?_
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨⟨φ g⁻¹, g⁻¹, rfl⟩, ?_⟩
    have hc : φ (Classical.choose (⟨g⁻¹, rfl⟩ : φ g⁻¹ ∈ Set.range φ)) = φ g⁻¹ :=
      Classical.choose_spec (⟨g⁻¹, rfl⟩ : φ g⁻¹ ∈ Set.range φ)
    apply QuotientGroup.eq.mpr
    have hm := H.inv_mem (h _ _ hc)
    simpa only [mul_inv_rev, inv_inv] using hm
  exact Subgroup.finiteIndex_of_finite_quotient

section Points

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- Extension of rational points to points with coefficients in `K`. -/
abbrev pointExtend (H : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints H →* H.affinePoints (CommAlgCat.of F K) :=
  (GaloisPoint.extend F K H).comp (rationalCoeffEquiv F H).toMonoidHom

variable {F K}

theorem pointExtend_map {H H' : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ H')
    (x : rationalPoints H) :
    pointExtend F K H' (rationalPoints.map f x) = pointExtend F K H x ≫ f.hom.hom := by
  simp only [pointExtend, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    rationalCoeffEquiv_map, affinePointsTarget_apply, GaloisPoint.extend, affinePointMap_apply,
    Category.assoc]

theorem conjugate_comp {H H' : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ H')
    (σ : K ≃ₐ[F] K) (y : H.affinePoints (CommAlgCat.of F K)) :
    GaloisPoint.conjugate F K H' σ (y ≫ f.hom.hom) =
      GaloisPoint.conjugate F K H σ y ≫ f.hom.hom := by
  simp only [GaloisPoint.conjugate, affinePointMap_apply, Category.assoc]

theorem conjugate_pointExtend (H : GroupScheme (Spec (CommRingCat.of F))) (σ : K ≃ₐ[F] K)
    (x : rationalPoints H) :
    GaloisPoint.conjugate F K H σ (pointExtend F K H x) = pointExtend F K H x :=
  GaloisPoint.conjugate_extend F K H σ _

theorem pointExtend_injective (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffine H.X.left] :
    Function.Injective (pointExtend F K H) :=
  (GaloisPoint.extend_injective F K H).comp (rationalCoeffEquiv F H).injective

/-- A point fixed by every coefficient automorphism of a Galois extension is the extension of
a rational point. -/
theorem exists_pointExtend_eq [IsGalois F K] (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] (y : H.affinePoints (CommAlgCat.of F K))
    (hy : ∀ σ : K ≃ₐ[F] K, GaloisPoint.conjugate F K H σ y = y) :
    ∃ x : rationalPoints H, pointExtend F K H x = y := by
  obtain ⟨x, hx⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K H y).mpr hy
  refine ⟨(rationalCoeffEquiv F H).symm x, ?_⟩
  simp only [pointExtend, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, hx]

/-- A finite family of points of an affine group locally of finite type is fixed by the fixing
subgroup of one finite intermediate field. -/
theorem exists_finite_fixing [Algebra.IsAlgebraic F K] (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] {J : Type u} [Finite J]
    (g : J → H.affinePoints (CommAlgCat.of F K)) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup, ∀ j, GaloisPoint.conjugate F K H σ (g j) = g j := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F K
    (fun j => GaloisPoint.coordinates F H K (g j))
  refine ⟨E, hE, fun σ hσ j => ?_⟩
  apply (GaloisPoint.coordinates F H K).injective
  ext a
  rw [GaloisPoint.coordinates_conjugate]
  exact DFunLike.congr_fun (hfix σ hσ j) a

/-- The coefficient action on a subgroup of points stable under it. -/
def stableAction (H : GroupScheme (Spec (CommRingCat.of F)))
    (W : Subgroup (H.affinePoints (CommAlgCat.of F K)))
    (hW : ∀ (σ : K ≃ₐ[F] K) x, x ∈ W → GaloisPoint.conjugate F K H σ x ∈ W) :
    (K ≃ₐ[F] K) →* MulAut W where
  toFun σ :=
    { toFun := fun w => ⟨GaloisPoint.conjugate F K H σ w, hW σ w w.2⟩
      invFun := fun w => ⟨GaloisPoint.conjugate F K H σ⁻¹ w, hW σ⁻¹ w w.2⟩
      left_inv := fun w => Subtype.ext (by
        simp only [← GaloisPoint.conjugate_mul, inv_mul_cancel, GaloisPoint.conjugate_one])
      right_inv := fun w => Subtype.ext (by
        simp only [← GaloisPoint.conjugate_mul, mul_inv_cancel, GaloisPoint.conjugate_one])
      map_mul' := fun w w' => Subtype.ext (map_mul _ _ _) }
  map_one' := MulEquiv.ext fun w => Subtype.ext (GaloisPoint.conjugate_one F K H w)
  map_mul' σ τ := MulEquiv.ext fun w => Subtype.ext (GaloisPoint.conjugate_mul F K H σ τ w)

theorem stableAction_val (H : GroupScheme (Spec (CommRingCat.of F)))
    (W : Subgroup (H.affinePoints (CommAlgCat.of F K)))
    (hW : ∀ (σ : K ≃ₐ[F] K) x, x ∈ W → GaloisPoint.conjugate F K H σ x ∈ W)
    (σ : K ≃ₐ[F] K) (w : W) :
    (stableAction H W hW σ w).val = GaloisPoint.conjugate F K H σ w.val := rfl

/-- Points of a finite scheme with coefficients in a field form a finite set. -/
theorem finite_points_of_isFinite (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsFinite H.X.hom] : Finite (H.affinePoints (CommAlgCat.of F K)) :=
  Langlands.AlgebraicGeometry.PointTopology.finite_ringPoint_of_isFinite F H.X K

end Points

section Lift

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

private theorem lift_geometric_point [IsAlgClosed K] {X Y : Over (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType X.hom] (f : X ⟶ Y) (hf : Function.Surjective f.left)
    (y : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)) ⟶ Y) :
    ∃ x, x ≫ f = y := by
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left Y.hom
  obtain ⟨x, hx⟩ := exists_rationalPoint_lift_of_mem_range f.left y.left
    (hf (y.left (IsLocalRing.closedPoint K)))
  have hX : x ≫ X.hom = ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))).hom := by
    rw [← Over.w f, ← Category.assoc, hx]
    exact Over.w y
  exact ⟨Over.homMk x hX, Over.OverMorphism.ext hx⟩

/-- Over an algebraically closed field every point of a connected reductive group is the
product of a point of a central torus and the image of a point of the simply connected
cover of the derived subgroup. -/
theorem exists_torus_mul_lift [IsAlgClosed K] {G D C : GroupScheme (Spec (CommRingCat.of F))}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {z : Z.toGrp ⟶ G} {d : D ⟶ G}
    {π : C ⟶ D} (h : IsSimplyConnectedDerivedCover d π) [LocallyOfFiniteType Z.toGrp.X.hom]
    (hsurj : Function.Surjective (subgroupProductMap z d).left)
    (g : G.affinePoints (CommAlgCat.of F K)) :
    ∃ t : GroupScheme.affinePoints Z.toGrp (CommAlgCat.of F K), ∃ x : C.affinePoints (CommAlgCat.of F K),
      g = (t ≫ z.hom.hom) * (x ≫ (π ≫ d).hom.hom) := by
  have : Smooth D.X.hom := h.isSimplyConnectedCover.isSemisimple.isConnectedReductive.smooth
  have : Smooth C.X.hom :=
    h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  have : LocallyOfFiniteType (Z.toGrp.X ⊗ D.X).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst Z.toGrp.X.hom D.X.hom ≫ Z.toGrp.X.hom)
    infer_instance
  obtain ⟨w, hw⟩ := lift_geometric_point F K (subgroupProductMap z d) hsurj g
  obtain ⟨x, hx⟩ := lift_geometric_point F K π.hom.hom
    h.isSimplyConnectedCover.isCentralIsogeny.surjective.1 (w ≫ snd Z.toGrp.X D.X)
  refine ⟨w ≫ fst Z.toGrp.X D.X, x, ?_⟩
  rw [← hw, subgroupProductMap, MonObj.comp_mul, Grp.comp_hom_hom, ← Category.assoc x, hx,
    Category.assoc, Category.assoc]

end Lift

section CentralPreimage

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- The points of the simply connected cover whose image in the ambient group is central form a
finite set. -/
theorem finite_centralPreimage {G D C : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G}
    {π : C ⟶ D} (h : IsSimplyConnectedDerivedCover d π) :
    Finite (((center G).comap (π ≫ d)).carrier
      ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)))) := by
  obtain ⟨E, c, -, hcrange, hcfin⟩ := derivedCentralIntersectionFiniteness F G D d
    h.isConnectedReductive h.isDerivedSubgroup
  have : IsFinite E.X.hom := hcfin
  have : IsFinite (kernel π).X.hom := h.isSimplyConnectedCover.isCentralIsogeny.kernel_isFinite
  have : Finite (E.affinePoints (CommAlgCat.of F K)) := finite_points_of_isFinite E
  have : Finite (GroupScheme.affinePoints (kernel π) (CommAlgCat.of F K)) :=
    finite_points_of_isFinite (kernel π)
  let ρ : C.affinePoints (CommAlgCat.of F K) → D.affinePoints (CommAlgCat.of F K) :=
    fun x => x ≫ π.hom.hom
  have hsub : ((((center G).comap (π ≫ d)).carrier
      ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) : Set _)) ⊆
      ρ ⁻¹' Set.range (fun e : E.affinePoints (CommAlgCat.of F K) => e ≫ c.hom.hom) := by
    intro x hx
    have hx' : x ≫ π.hom.hom ∈ ((center G).comap d).carrier
        ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) := by
      rw [SubgroupFunctor.mem_comap]
      have hx2 := SubgroupFunctor.mem_comap.mp hx
      rwa [Grp.comp_hom_hom, ← Category.assoc] at hx2
    rw [← hcrange, SubgroupFunctor.mem_range] at hx'
    exact hx'
  have hfin : (ρ ⁻¹' Set.range
      (fun e : E.affinePoints (CommAlgCat.of F K) => e ≫ c.hom.hom)).Finite := by
    apply Set.Finite.preimage' (Set.finite_range _)
    intro b _
    by_cases hne : (ρ ⁻¹' {b}).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      apply ((Set.finite_range (fun k : GroupScheme.affinePoints (kernel π) (CommAlgCat.of F K) =>
        k ≫ (kernelι π).hom.hom)).image (fun k => x₀ * k)).subset
      intro x hx
      have hk : (x₀⁻¹ * x) ≫ π.hom.hom = 1 := by
        rw [MonObj.mul_comp, GrpObj.inv_comp]
        have e1 : x₀ ≫ π.hom.hom = b := hx₀
        have e2 : x ≫ π.hom.hom = b := hx
        rw [e1, e2, inv_mul_cancel]
      obtain ⟨k, hk'⟩ := (mem_range_kernelι_iff π (x₀⁻¹ * x)).mpr hk
      let k' : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)) ⟶ (kernel π).X := k
      have hk'' : k' ≫ (kernelι π).hom.hom = x₀⁻¹ * x := hk'
      refine ⟨k' ≫ (kernelι π).hom.hom, ⟨k', rfl⟩, ?_⟩
      show x₀ * (k' ≫ (kernelι π).hom.hom) = x
      rw [hk'', mul_inv_cancel_left]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  exact (hfin.subset hsub).to_subtype

end CentralPreimage

section Decomposition

variable {F : Type u} [Field F]

/-- A rational point of the Levi whose image is a central-torus point times the image of a point
of the cover lies in the product of the scheme centre with the image of the preimage. -/
theorem mem_of_decomposition {P N G C : GroupScheme (Spec (CommRingCat.of F))}
    {Z A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ G} {i : N ⟶ G}
    {j : P ⟶ C} {f : P ⟶ N} {q : C ⟶ G} {z : Z.toGrp ⟶ G}
    (hi : (torusCentralizer a).IsRepresentedBy i) (hsq : j ≫ q = f ≫ i)
    (hrange : SubgroupFunctor.range j = (SubgroupFunctor.range i).comap q) (hz : IsCentral z)
    (ν : rationalPoints N) (ζ : rationalPoints Z.toGrp) (y₀ : rationalPoints C)
    (hν : rationalPoints.map i ν = rationalPoints.map z ζ * rationalPoints.map q y₀) :
    ν ∈ (rationalPoints.map f).range ⊔ schemeCenterPoints N := by
  have : Mono i.hom.hom := hi.1
  have hν' : ν ≫ i.hom.hom = (ζ ≫ z.hom.hom) * (y₀ ≫ q.hom.hom) := hν
  have hζ : ζ ≫ z.hom.hom ∈ (torusCentralizer a).carrier _ :=
    fun V b t => hz _ ζ V b (t ≫ a.hom.hom)
  rw [← hi.2] at hζ
  obtain ⟨m, hm⟩ := SubgroupFunctor.mem_range.mp hζ
  have hmc : m ∈ schemeCenterPoints N := by
    intro T' b w
    have hc := hz _ ζ T' b (w ≫ i.hom.hom)
    show (b ≫ m) * w = w * (b ≫ m)
    apply (cancel_mono i.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, hm]
    exact hc.eq
  have hy₀ : y₀ ∈ (SubgroupFunctor.range j).carrier _ := by
    rw [hrange, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
    refine ⟨m⁻¹ * ν, ?_⟩
    rw [MonObj.mul_comp, GrpObj.inv_comp, hm, hν', inv_mul_cancel_left]
  obtain ⟨p, hp⟩ := SubgroupFunctor.mem_range.mp hy₀
  have hdec : ν = m * rationalPoints.map f p := by
    apply (cancel_mono i.hom.hom).mp
    change ν ≫ i.hom.hom = (m * (p ≫ f.hom.hom)) ≫ i.hom.hom
    rw [MonObj.mul_comp, hm, Category.assoc, ← Grp.comp_hom_hom, ← hsq, Grp.comp_hom_hom,
      ← Category.assoc, hp]
    exact hν'
  rw [hdec]
  exact mul_mem (Subgroup.mem_sup_right hmc) (Subgroup.mem_sup_left ⟨p, rfl⟩)

end Decomposition

/-- The rational image of the covering Levi has finite index after adjoining the scheme
centre. -/
theorem finiteIndex {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {P N G D C : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} {π : C ⟶ D}
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ G} {i : N ⟶ G}
    {j : P ⟶ C} {f : P ⟶ N}
    (h : IsSimplyConnectedDerivedCover d π) (hi : (torusCentralizer a).IsRepresentedBy i)
    (hsq : j ≫ π ≫ d = f ≫ i)
    (hrange : SubgroupFunctor.range j = (SubgroupFunctor.range i).comap (π ≫ d)) :
    ((rationalPoints.map f).range ⊔ schemeCenterPoints N).FiniteIndex := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : IsAffineHom G.X.hom := h.isConnectedReductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hCred :=
    h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom C.X.hom := hCred.isAffineHom
  have : Smooth C.X.hom := hCred.smooth
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  obtain ⟨Z, z, hZa, hZl, -, hzc, hz, hsurj⟩ := reductiveCentralTorusSurjectivity F G D d
    h.isConnectedReductive h.isDerivedSubgroup
  have : IsAffine Z.toGrp.X.left := isAffine_of_isAffineHom Z.toGrp.X.hom
  have : Mono z.hom.hom := hzc.mono_overHom
  -- The finite group of points of the cover with central image.
  let W : Subgroup (C.affinePoints (CommAlgCat.of F K)) :=
    ((center G).comap (π ≫ d)).carrier ((algSpec (CommRingCat.of F)).obj
      (op (CommAlgCat.of F K)))
  have : Finite W := finite_centralPreimage F K h
  have hW : ∀ (σ : K ≃ₐ[F] K) x, x ∈ W → GaloisPoint.conjugate F K C σ x ∈ W :=
    fun σ x hx => ((center G).comap (π ≫ d)).comp_mem _ hx
  let α := stableAction C W hW
  have hα : ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup, α σ = 1 := by
    obtain ⟨E, hE, hfix⟩ := exists_finite_fixing C (J := W) (fun w => w.val)
    exact ⟨E, hE, fun σ hσ => MulEquiv.ext fun w => Subtype.ext (hfix σ hσ w)⟩
  -- Lifts of the images of rational points of the Levi.
  choose t x hlift using fun n : rationalPoints N =>
    exists_torus_mul_lift F K h hsurj (pointExtend F K G (rationalPoints.map i n))
  have hmem : ∀ n σ, (x n)⁻¹ * GaloisPoint.conjugate F K C σ (x n) ∈ W := by
    intro n σ
    rw [SubgroupFunctor.mem_comap]
    set g := pointExtend F K G (rationalPoints.map i n) with hg_def
    have hg : GaloisPoint.conjugate F K G σ g = g := conjugate_pointExtend G σ _
    have h1 : g = (t n ≫ z.hom.hom) * (x n ≫ (π ≫ d).hom.hom) := hlift n
    have h2 : g = (GaloisPoint.conjugate F K Z.toGrp σ (t n) ≫ z.hom.hom) *
        (GaloisPoint.conjugate F K C σ (x n) ≫ (π ≫ d).hom.hom) := by
      conv_lhs => rw [← hg, h1]
      rw [map_mul, conjugate_comp, conjugate_comp]
    have hA : t n ≫ z.hom.hom ∈ (center G).carrier _ := hz _ (t n)
    have hB : GaloisPoint.conjugate F K Z.toGrp σ (t n) ≫ z.hom.hom ∈ (center G).carrier _ :=
      hz _ _
    have hAB := mul_mem hA (inv_mem hB)
    have hc : Commute ((t n ≫ z.hom.hom) *
        (GaloisPoint.conjugate F K Z.toGrp σ (t n) ≫ z.hom.hom)⁻¹) g := by
      have := hAB _ (𝟙 _) g
      simpa only [Category.id_comp] using this
    have e1 : x n ≫ (π ≫ d).hom.hom = (t n ≫ z.hom.hom)⁻¹ * g := by
      rw [h1, inv_mul_cancel_left]
    have e2 : GaloisPoint.conjugate F K C σ (x n) ≫ (π ≫ d).hom.hom =
        (GaloisPoint.conjugate F K Z.toGrp σ (t n) ≫ z.hom.hom)⁻¹ * g := by
      conv_rhs => rw [h2]
      rw [inv_mul_cancel_left]
    rw [MonObj.mul_comp, GrpObj.inv_comp, e1, e2]
    have e3 : ((t n ≫ z.hom.hom)⁻¹ * g)⁻¹ *
        ((GaloisPoint.conjugate F K Z.toGrp σ (t n) ≫ z.hom.hom)⁻¹ * g) =
        g⁻¹ * (((t n ≫ z.hom.hom) *
          (GaloisPoint.conjugate F K Z.toGrp σ (t n) ≫ z.hom.hom)⁻¹) * g) := by
      group
    rw [e3, hc.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hAB
  let c : rationalPoints N → (K ≃ₐ[F] K) → W := fun n σ => ⟨_, hmem n σ⟩
  have hcoc : ∀ n σ τ, c n (σ * τ) = c n σ * α σ (c n τ) := by
    intro n σ τ
    apply Subtype.ext
    change (x n)⁻¹ * GaloisPoint.conjugate F K C (σ * τ) (x n) =
      (x n)⁻¹ * GaloisPoint.conjugate F K C σ (x n) *
        GaloisPoint.conjugate F K C σ ((x n)⁻¹ * GaloisPoint.conjugate F K C τ (x n))
    rw [GaloisPoint.conjugate_mul, map_mul, map_inv]
    group
  have hfixc : ∀ n, ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup, c n σ = 1 := by
    intro n
    obtain ⟨E, hE, hfix⟩ := exists_finite_fixing C (J := PUnit) (fun _ => x n)
    refine ⟨E, hE, fun σ hσ => Subtype.ext ?_⟩
    change (x n)⁻¹ * GaloisPoint.conjugate F K C σ (x n) = 1
    rw [hfix σ hσ PUnit.unit, inv_mul_cancel]
  have hfinite := LocalField.finiteGaloisCocycles F K W α hα
  have hcfin : (Set.range c).Finite :=
    hfinite.subset (by
      rintro _ ⟨n, rfl⟩
      exact ⟨hcoc n, hfixc n⟩)
  apply finiteIndex_of_fibres _ c hcfin
  intro n n' hnn
  have hval : ∀ σ, (x n)⁻¹ * GaloisPoint.conjugate F K C σ (x n) =
      (x n')⁻¹ * GaloisPoint.conjugate F K C σ (x n') :=
    fun σ => congrArg Subtype.val (congrFun hnn σ)
  -- The ratio of the two lifts in the cover is rational.
  have hy : ∀ σ, GaloisPoint.conjugate F K C σ (x n' * (x n)⁻¹) = x n' * (x n)⁻¹ := by
    intro σ
    have e : GaloisPoint.conjugate F K C σ (x n) =
        x n * ((x n)⁻¹ * GaloisPoint.conjugate F K C σ (x n)) := by group
    have e' : GaloisPoint.conjugate F K C σ (x n') =
        x n' * ((x n')⁻¹ * GaloisPoint.conjugate F K C σ (x n')) := by group
    rw [map_mul, map_inv, e, e', hval σ]
    group
  obtain ⟨c₀, hc₀⟩ := exists_pointExtend_eq C (x n' * (x n)⁻¹) hy
  -- The image of the ratio of the two Levi points.
  have hρ : pointExtend F K G (rationalPoints.map i (n' * n⁻¹)) =
      ((t n' * (t n)⁻¹) ≫ z.hom.hom) * ((x n' * (x n)⁻¹) ≫ (π ≫ d).hom.hom) := by
    have hcomm : Commute ((x n' ≫ (π ≫ d).hom.hom) * (x n ≫ (π ≫ d).hom.hom)⁻¹)
        (t n ≫ z.hom.hom)⁻¹ := by
      have := hz _ (t n) _ (𝟙 _) ((x n' ≫ (π ≫ d).hom.hom) * (x n ≫ (π ≫ d).hom.hom)⁻¹)
      simp only [Category.id_comp] at this
      exact this.symm.inv_right
    rw [map_mul, map_inv, map_mul, map_inv, hlift n, hlift n', MonObj.mul_comp, GrpObj.inv_comp,
      MonObj.mul_comp, GrpObj.inv_comp]
    calc (t n' ≫ z.hom.hom) * (x n' ≫ (π ≫ d).hom.hom) *
          ((t n ≫ z.hom.hom) * (x n ≫ (π ≫ d).hom.hom))⁻¹ =
        (t n' ≫ z.hom.hom) * (((x n' ≫ (π ≫ d).hom.hom) * (x n ≫ (π ≫ d).hom.hom)⁻¹) *
          (t n ≫ z.hom.hom)⁻¹) := by group
      _ = (t n' ≫ z.hom.hom) * ((t n ≫ z.hom.hom)⁻¹ *
          ((x n' ≫ (π ≫ d).hom.hom) * (x n ≫ (π ≫ d).hom.hom)⁻¹)) := by rw [hcomm.eq]
      _ = _ := by group
  -- The central torus factor of the ratio is rational.
  have hsz : (t n' * (t n)⁻¹) ≫ z.hom.hom =
      pointExtend F K G (rationalPoints.map i (n' * n⁻¹)) *
        ((x n' * (x n)⁻¹) ≫ (π ≫ d).hom.hom)⁻¹ := by
    rw [hρ, mul_inv_cancel_right]
  have hs : ∀ σ, GaloisPoint.conjugate F K Z.toGrp σ (t n' * (t n)⁻¹) = t n' * (t n)⁻¹ := by
    intro σ
    apply (cancel_mono z.hom.hom).mp
    rw [← conjugate_comp, hsz, map_mul, map_inv, conjugate_pointExtend, conjugate_comp, hy σ]
  obtain ⟨z₀, hz₀⟩ := exists_pointExtend_eq Z.toGrp (t n' * (t n)⁻¹) hs
  have hrat : rationalPoints.map i (n' * n⁻¹) =
      rationalPoints.map z z₀ * rationalPoints.map (π ≫ d) c₀ := by
    apply pointExtend_injective (K := K) G
    rw [hρ, map_mul, pointExtend_map, pointExtend_map, hz₀, hc₀]
  exact mem_of_decomposition hi hsq hrange hz (n' * n⁻¹) z₀ c₀ hrat

/-- Points of the scheme centre act trivially on the Lie algebra. -/
theorem adjoint_eq_self {F : Type u} [Field F] (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom M.X.hom] (r : rationalPoints M) (hr : r ∈ schemeCenterPoints M)
    (X : Additive (lieKernel M F)) : adjoint M F (rationalCoeffEquiv F M r) X = X :=
  Lie.adjoint_eq_self_of_mem_scheme_center M (rationalCoeffEquiv F M r)
    ((center M).comp_mem (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso F).hom hr) X

end LeviCoverIndexProof

open LeviCoverIndexProof in
/-- The rational image of the covering Levi has finite index after adjoining the scheme
centre, and the scheme centre acts trivially on the Lie algebra. -/
theorem leviCoverIndex : LeviCoverIndexStatement := by
  intro F K _ _ _ _ _ _ _ _ p n f hf
  refine ⟨?_, fun r hr X => adjoint_eq_self n.group r hr X⟩
  obtain ⟨G, D, C, d, π, A, a, i, j, h, -, hi, -, hsq, hrange⟩ := hf
  exact finiteIndex (K := K) h hi hsq hrange

end Langlands.Endoscopy.Weighted
