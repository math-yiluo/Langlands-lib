import Langlands.Endoscopy.Rigid.InnerTwist
import Langlands.GroupScheme.Rational.FiniteGaloisProjectiveTwist
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.GaloisCocycleRefinement
import Langlands.Cohomology.Profinite.OpenNormal

/-! # Existence of rigid inner twists with a prescribed class (Kaletha 2016, §5.1) -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy GroupScheme

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

section Field

variable (W : UExtension F K)

/-- A locally constant function on `W` is invariant under right translation by an open
normal subgroup. -/
theorem exists_openNormalSubgroup_mul_right {X : Type*} {f : W.carrier → X}
    (hf : IsLocallyConstant f) :
    ∃ U : OpenNormalSubgroup W.carrier, ∀ (w v : W.carrier), v ∈ U → f (w * v) = f w := by
  have hf' : IsLocallyConstant (fun x : Fin 1 → W.carrier => f (x 0)) :=
    hf.comp_continuous (continuous_apply 0)
  obtain ⟨U, hU⟩ := ProfiniteCohomology.exists_openNormalSubgroup_pi_of_isLocallyConstant hf'
  refine ⟨U, fun w v hv => ?_⟩
  exact (hU (fun _ => w) (fun _ => w * v) (fun _ => by simpa using hv)).symm

/-- The image in `Γ = Gal(K/F)` of an open subgroup of `W` is closed. -/
theorem isClosed_map_proj (U : OpenSubgroup W.carrier) :
    IsClosed ((U.toSubgroup.map W.proj : Subgroup (K ≃ₐ[F] K)) : Set (K ≃ₐ[F] K)) := by
  have : T2Space (K ≃ₐ[F] K) := krullTopology_t2
  rw [Subgroup.coe_map]
  exact ((U.isClosed.isCompact).image W.continuous_proj).isClosed

/-- The image in `Γ = Gal(K/F)` of an open subgroup of `W` is open. -/
theorem isOpen_map_proj (U : OpenSubgroup W.carrier) :
    IsOpen ((U.toSubgroup.map W.proj : Subgroup (K ≃ₐ[F] K)) : Set (K ≃ₐ[F] K)) := by
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (U.toSubgroup.map W.proj).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero
      (Subgroup.index_map_dvd _ W.surjective_proj)⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isClosed_map_proj W U)

/-- The image in `Γ` of an open normal subgroup of `W` is the fixing subgroup of a finite
Galois subextension of `K/F`. -/
theorem exists_intermediateField_fixingSubgroup (U : OpenNormalSubgroup W.carrier) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ IsGalois F E ∧
      E.fixingSubgroup = U.toSubgroup.map W.proj := by
  let H : ClosedSubgroup (K ≃ₐ[F] K) :=
    ⟨U.toSubgroup.map W.proj, isClosed_map_proj W U.toOpenSubgroup⟩
  have hfix : (IntermediateField.fixedField (H : Subgroup (K ≃ₐ[F] K))).fixingSubgroup =
      U.toSubgroup.map W.proj :=
    InfiniteGalois.fixingSubgroup_fixedField H
  refine ⟨IntermediateField.fixedField (H : Subgroup (K ≃ₐ[F] K)), ?_, ?_, hfix⟩
  · apply (InfiniteGalois.isOpen_iff_finite _).mp
    change IsOpen ((IntermediateField.fixedField
      (H : Subgroup (K ≃ₐ[F] K))).fixingSubgroup : Set (K ≃ₐ[F] K))
    rw [hfix]
    exact isOpen_map_proj W U.toOpenSubgroup
  · apply (InfiniteGalois.normal_iff_isGalois _).mp
    rw [hfix]
    have : U.toSubgroup.Normal := U.isNormal'
    exact Subgroup.Normal.map inferInstance W.proj W.surjective_proj

end Field

section Points

variable {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}

omit [IsGalois F K] in
theorem commute_of_mem_pointSubgroup (hz : IsCentral z) {x : G.affinePoints (CommAlgCat.of F K)}
    (hx : x ∈ pointSubgroup K z) (g : G.affinePoints (CommAlgCat.of F K)) : Commute x g := by
  obtain ⟨y, rfl⟩ := hx
  exact GroupScheme.commute_of_mem_center (hz _ y) g

omit [IsGalois F K] in
/-- Points of `Z` mapping into points of `G` of the subextension descend along the mono `z`. -/
theorem exists_eq_affinePointsTarget (E : IntermediateField F K) [IsGalois E K]
    [IsAffine G.X.left] [IsAffine Z.X.left] [Mono z.hom.hom] (D : G.affinePoints (CommAlgCat.of F E))
    (y : Z.affinePoints (CommAlgCat.of F K))
    (h : GaloisPoint.relativeExtend F E K G D = Z.affinePointsTarget z (CommAlgCat.of F K) y) :
    ∃ y' : Z.affinePoints (CommAlgCat.of F E), D = Z.affinePointsTarget z (CommAlgCat.of F E) y' := by
  have hy : y ∈ GaloisPoint.relativeFixedSubgroup F E K Z := by
    intro τ
    apply (cancel_mono z.hom.hom).mp
    have h1 := affinePointsTarget_smul z (τ.restrictScalars F) y
    have h2 := GaloisPoint.relativeConjugate_extend F E K G τ D
    rw [h] at h2
    exact h1.trans h2
  refine ⟨GaloisPoint.relativeAlgebraicDescend F E K Z ⟨y, hy⟩, ?_⟩
  apply GaloisPoint.relativeExtend_injective F E K G
  rw [h]
  have hd := GaloisPoint.relativeExtend_relativeAlgebraicDescend F E K Z ⟨y, hy⟩
  change GaloisCocycle.coverMap F E K ≫ GaloisPoint.relativeAlgebraicDescend F E K Z ⟨y, hy⟩ =
    y at hd
  change y ≫ z.hom.hom = GaloisCocycle.coverMap F E K ≫
    (GaloisPoint.relativeAlgebraicDescend F E K Z ⟨y, hy⟩ ≫ z.hom.hom)
  rw [← Category.assoc, hd]

end Points

section Cocycle

variable {W : UExtension F K} {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}
  (c : RigidCocycle W (G.affinePoints (CommAlgCat.of F K)) (pointSubgroup K z))
  {U : OpenNormalSubgroup W.carrier}
  (hU : ∀ (w v : W.carrier), v ∈ U → c.val.val (w * v) = c.val.val w)

include hU in
/-- The values of a rigid cocycle are fixed by the image of an open normal subgroup on whose
cosets it is constant. -/
theorem proj_smul_eq_of_mem (w : W.carrier) {v : W.carrier} (hv : v ∈ U) :
    W.proj v • c.val.val w = c.val.val w := by
  have h1 : c.val.val v = 1 := by
    have h := hU 1 v hv
    rwa [one_mul, cocycle_one] at h
  have h3 : c.val.val (v * w) = c.val.val w := by
    have hmem : w⁻¹ * v * w ∈ U := by
      have := U.isNormal'.conj_mem v hv w⁻¹
      rwa [inv_inv] at this
    have h := hU w (w⁻¹ * v * w) hmem
    rwa [show w * (w⁻¹ * v * w) = v * w by group] at h
  rw [c.val.property, h1, one_mul] at h3
  exact h3

include hU in
/-- Two elements of `W` with the same image in `Gal(E/F)` have rigid cocycle values differing
by a point of `Z`, when `E` is fixed by the image of `U`. -/
theorem inv_mul_mem_pointSubgroup (E : IntermediateField F K) [Normal F E]
    (hE : E.fixingSubgroup ≤ U.toSubgroup.map W.proj) (w w' : W.carrier)
    (h : (W.proj w).restrictNormal E = (W.proj w').restrictNormal E) :
    (c.val.val w)⁻¹ * c.val.val w' ∈ pointSubgroup K z := by
  have hfix : W.proj (w⁻¹ * w') ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker]
    change AlgEquiv.restrictNormalHom E (W.proj (w⁻¹ * w')) = 1
    rw [map_mul, map_inv, map_mul, map_inv]
    change ((W.proj w).restrictNormal E)⁻¹ * (W.proj w').restrictNormal E = 1
    rw [h, inv_mul_cancel]
  obtain ⟨v, hv, hvw⟩ := hE hfix
  have hker : v⁻¹ * (w⁻¹ * w') ∈ W.proj.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hvw, inv_mul_cancel]
  rw [← W.range_incl] at hker
  obtain ⟨y, hy⟩ := hker
  have hw' : w' = w * v * W.incl y := by
    rw [hy]
    group
  obtain ⟨φ, -, hφZ, hφ⟩ := c.property.2
  rw [hw', c.val.property, hU w v hv, hφ, inv_mul_cancel_left, UExtension.smul_def]
  exact smul_mem_pointSubgroup z _ _ (hφZ y)

end Cocycle

section Construction

variable {W : UExtension F K} {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}
  (c : W.carrier → G.affinePoints (CommAlgCat.of F K))
  (E : IntermediateField F K)

variable (W) in
/-- A lift to `W` of an automorphism of the subextension `E/F`. -/
def liftW (σ : E ≃ₐ[F] E) : W.carrier :=
  Function.surjInv W.surjective_proj (σ.liftNormal K)

theorem restrictNormal_proj_liftW [Normal F E] (σ : E ≃ₐ[F] E) :
    (W.proj (liftW W E σ)).restrictNormal E = σ := by
  rw [liftW, Function.surjInv_eq W.surjective_proj]
  exact AlgEquiv.restrict_liftNormal _ _

variable [IsAffine G.X.left]

/-- The values of a cochain on `W` fixed by `Gal(K/E)`, descended to `E`-points along chosen
lifts of the elements of `Gal(E/F)`. -/
def descendedValue
    (hfix : ∀ (w : W.carrier) (τ : K ≃ₐ[F] K), τ ∈ E.fixingSubgroup → τ • c w = c w)
    (σ : E ≃ₐ[F] E) : G.affinePoints (CommAlgCat.of F E) :=
  GaloisPoint.relativeAlgebraicDescend F E K G
    ⟨c (liftW W E σ), fun τ => hfix _ (τ.restrictScalars F)
      ((E.fixingSubgroupEquiv).symm τ).property⟩

theorem relativeExtend_descendedValue
    (hfix : ∀ (w : W.carrier) (τ : K ≃ₐ[F] K), τ ∈ E.fixingSubgroup → τ • c w = c w)
    (σ : E ≃ₐ[F] E) :
    GaloisPoint.relativeExtend F E K G (descendedValue c E hfix σ) = c (liftW W E σ) :=
  GaloisPoint.relativeExtend_relativeAlgebraicDescend F E K G _

theorem coverMap_comp_descendedValue
    (hfix : ∀ (w : W.carrier) (τ : K ≃ₐ[F] K), τ ∈ E.fixingSubgroup → τ • c w = c w)
    (σ : E ≃ₐ[F] E) :
    GaloisCocycle.coverMap F E K ≫ descendedValue c E hfix σ = c (liftW W E σ) :=
  relativeExtend_descendedValue c E hfix σ

/-- The coboundary defect of the descended values is central: it is the image of a point
of `Z`. -/
theorem descendedValue_defect [Normal F E] [IsAffine Z.X.left] [Mono z.hom.hom] (hz : IsCentral z)
    (hfix : ∀ (w : W.carrier) (τ : K ≃ₐ[F] K), τ ∈ E.fixingSubgroup → τ • c w = c w)
    (hcoc : ∀ v w, c (v * w) = c v * W.proj v • c w)
    (hmem : ∀ w w', (W.proj w).restrictNormal E = (W.proj w').restrictNormal E →
      (c w)⁻¹ * c w' ∈ pointSubgroup K z)
    (σ τ : E ≃ₐ[F] E) {T : Over (Spec (CommRingCat.of F))}
    (a : T ⟶ GaloisCocycle.cover F E) (g : T ⟶ G.X) :
    Commute (a ≫ ((descendedValue c E hfix (σ * τ))⁻¹ *
      (descendedValue c E hfix σ *
        GaloisPoint.conjugate F E G σ (descendedValue c E hfix τ)))) g := by
  have hconj := GaloisPoint.relativeExtend_conjugate F E K G (W.proj (liftW W E σ))
    (descendedValue c E hfix τ)
  rw [restrictNormal_proj_liftW] at hconj
  have hext : GaloisPoint.relativeExtend F E K G ((descendedValue c E hfix (σ * τ))⁻¹ *
      (descendedValue c E hfix σ * GaloisPoint.conjugate F E G σ (descendedValue c E hfix τ))) =
        (c (liftW W E (σ * τ)))⁻¹ * c (liftW W E σ * liftW W E τ) := by
    rw [hcoc, map_mul, map_inv, map_mul, hconj, relativeExtend_descendedValue,
      relativeExtend_descendedValue, relativeExtend_descendedValue]
    rfl
  have hres : (W.proj (liftW W E (σ * τ))).restrictNormal E =
      (W.proj (liftW W E σ * liftW W E τ)).restrictNormal E := by
    rw [map_mul]
    change _ = AlgEquiv.restrictNormalHom E (W.proj (liftW W E σ) * W.proj (liftW W E τ))
    rw [map_mul]
    change _ = (W.proj (liftW W E σ)).restrictNormal E * (W.proj (liftW W E τ)).restrictNormal E
    rw [restrictNormal_proj_liftW, restrictNormal_proj_liftW, restrictNormal_proj_liftW]
  obtain ⟨y, hy⟩ := hmem _ _ hres
  obtain ⟨y', hy'⟩ := exists_eq_affinePointsTarget E _ y (hext.trans hy.symm)
  rw [hy', affinePointsTarget_apply, ← Category.assoc]
  exact GroupScheme.commute_of_mem_center (hz T (a ≫ y')) g

/-- Local isomorphisms on the points of the cover `Spec E → Spec F`, restricted to the
points of `Spec K` through `Spec K → Spec E`. -/
def pullbackIso {H : GroupScheme (Spec (CommRingCat.of F))}
    (e : LocalGroupIso G H (GaloisCocycle.cover F E)) : LocalGroupIso G H (pointTest F K) where
  toFun a := e.toFun (a ≫ GaloisCocycle.coverMap F E K)
  naturality t a g := by
    rw [Category.assoc]
    exact e.naturality t _ g

end Construction

/-- **Existence of rigid inner twists with a prescribed cocycle** (Kaletha 2016, §5.1). For
an affine group `G` over `F`, an affine group `Z` with a central monomorphism `z : Z → G`
and a rigid cocycle `c ∈ Z¹(u → W, Z → G)`, there is a rigid inner twist of `G` realized by
`z` with cocycle `c` and affine target. -/
theorem exists_rigidInnerTwist_of_cocycle (W : UExtension F K)
    {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G} [Mono z.hom.hom]
    (hG : IsAffineHom G.X.hom) (hZ : IsAffineHom Z.X.hom) (hz : IsCentral z)
    (c : RigidCocycle W (G.affinePoints (CommAlgCat.of F K)) (pointSubgroup K z)) :
    ∃ t : RigidInnerTwist W G z, IsAffineHom t.target.X.hom ∧ t.cocycle = c := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine Z.X.left := isAffine_of_isAffineHom Z.X.hom
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_mul_right W c.property.1
  obtain ⟨E, hEfin, hEgal, hE⟩ := exists_intermediateField_fixingSubgroup W U
  have hfix : ∀ (w : W.carrier) (τ : K ≃ₐ[F] K), τ ∈ E.fixingSubgroup →
      τ • c.val.val w = c.val.val w := by
    intro w τ hτ
    rw [hE] at hτ
    obtain ⟨v, hv, rfl⟩ := hτ
    exact proj_smul_eq_of_mem c hU w hv
  have hmem := inv_mul_mem_pointSubgroup c hU E hE.le
  obtain ⟨H, e, hH, he⟩ := GaloisCocycle.exists_projectiveTwist (descendedValue c.val.val E hfix)
    (fun σ τ T a g => descendedValue_defect c.val.val E hz hfix c.val.property hmem σ τ a g) hG
  refine ⟨⟨H, pullbackIso E e, c, fun w g => ?_⟩, hH, rfl⟩
  rw [MulEquiv.symm_apply_eq]
  change GaloisCocycle.arrow F K (W.proj w) ≫
      e.toFun (𝟙 _ ≫ GaloisCocycle.coverMap F E K)
        (GaloisCocycle.arrow F K (W.proj w)⁻¹ ≫ g) =
    e.toFun (𝟙 _ ≫ GaloisCocycle.coverMap F E K) (c.val.val w * g * (c.val.val w)⁻¹)
  rw [← e.naturality, ← Category.assoc (GaloisCocycle.arrow F K (W.proj w))
      (GaloisCocycle.arrow F K (W.proj w)⁻¹), ← GaloisCocycle.arrow_mul, mul_inv_cancel,
    GaloisCocycle.arrow_one, Category.id_comp, Category.id_comp,
    GaloisCocycle.arrow_coverMap, he, coverMap_comp_descendedValue]
  congr 1
  have hm := hmem w (liftW W E ((W.proj w).restrictNormal E))
    (restrictNormal_proj_liftW E _).symm
  have hcomm := commute_of_mem_pointSubgroup hz hm g
  generalize c.val.val (liftW W E ((W.proj w).restrictNormal E)) = d at hcomm ⊢
  calc d * g * d⁻¹ = c.val.val w * (((c.val.val w)⁻¹ * d) * g) * ((c.val.val w)⁻¹ * d)⁻¹ *
        (c.val.val w)⁻¹ := by group
    _ = c.val.val w * (g * ((c.val.val w)⁻¹ * d)) * ((c.val.val w)⁻¹ * d)⁻¹ *
        (c.val.val w)⁻¹ := by rw [hcomm.eq]
    _ = c.val.val w * g * (c.val.val w)⁻¹ := by group

/-- **Every class of `H¹(u → W, Z → G)` is the class of a rigid inner twist** (Kaletha 2016,
§5.1), whose target is moreover affine. -/
theorem exists_rigidInnerTwist_of_class (W : UExtension F K)
    {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G} [Mono z.hom.hom]
    (hG : IsAffineHom G.X.hom) (hZ : IsAffineHom Z.X.hom) (hz : IsCentral z)
    (x : SchemeRigidH1 W z) :
    ∃ t : RigidInnerTwist W G z, IsAffineHom t.target.X.hom ∧ t.cohomologyClass = x := by
  induction x using Quotient.ind with
  | _ c =>
    obtain ⟨t, ht, htc⟩ := exists_rigidInnerTwist_of_cocycle W hG hZ hz c
    exact ⟨t, ht, by rw [RigidInnerTwist.cohomologyClass, htc]; rfl⟩

end Langlands.Endoscopy.Rigid
