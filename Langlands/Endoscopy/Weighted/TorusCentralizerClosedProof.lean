import Mathlib.RingTheory.Etale.Descent
import Langlands.Endoscopy.Weighted.TorusCentralizerClosed
import Langlands.Endoscopy.Weighted.ToralOrbitClosedProof
import Langlands.AlgebraicGeometry.PointTopology.AdicSmoothPointLifting

/-! # Closed rational Lie orbits with maximal torus centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme AlgebraicGeometry.PointTopology

universe u

/-- On some principal open defined by a nonzero function, the map on field points
has open image relative to the zero locus of the kernel. -/
def HasOrbitPatch {F : Type u} [Field F] [TopologicalSpace F]
    {A C : Type u} [CommRing A] [Algebra F A] [CommRing C] [Algebra F C]
    (φ : C →ₐ[F] A) : Prop :=
  ∃ f : A, f ≠ 0 ∧ ∃ V : Set (AlgPoint F C F), IsOpen V ∧
    V ∩ {y | ∀ u, φ u = 0 → y u = 0} = AlgPoint.precomp φ '' {x | x f ≠ 0}

/-- The smooth localization suffices in any characteristic. -/
theorem HasOrbitPatch.of_smooth_away {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A C : Type u} [CommRing A] [Algebra F A] [CommRing C] [Algebra F C]
    (φ : C →ₐ[F] A)
    (h : ∃ f : A, f ≠ 0 ∧
      @Algebra.Smooth φ.range _ (Localization.Away f) _ OreLocalization.instAlgebra) :
    HasOrbitPatch φ := by
  let B := φ.range
  have hsurj := φ.rangeRestrict_surjective
  obtain ⟨f, hf0, hs⟩ := h
  let L := Localization.Away f
  let ψ : B →ₐ[F] L := (Algebra.algHom F A L).comp B.val
  have hψ : (ψ : B →+* L).Smooth := by
    have h' := (@RingHom.smooth_algebraMap B L _ _ OreLocalization.instAlgebra).mpr hs
    convert h' using 1
    ext b
    change algebraMap A L (b : A) = _
    rw [@IsScalarTower.algebraMap_apply B A L _ _ _ _ OreLocalization.instAlgebra]
    rfl
  have hO := (isOpenMap_precomp_of_smooth_localField F ψ hψ).isOpen_range
  obtain ⟨V, hV, hVO⟩ := (AlgPoint.isEmbedding_precomp_of_surjective (S := F) φ.rangeRestrict
    hsurj).isInducing.isOpen_iff.mp hO
  refine ⟨f, hf0, V, hV, ?_⟩
  ext y
  constructor
  · rintro ⟨hyV, hyZ⟩
    have hk : RingHom.ker φ.rangeRestrict.toRingHom ≤ RingHom.ker y.toAlgHom.toRingHom := by
      intro u hu
      refine hyZ u ?_
      have hu' : φ.rangeRestrict u = 0 := hu
      simpa using congrArg Subtype.val hu'
    let q : AlgPoint F B F := AlgPoint.ofAlgHom (φ.rangeRestrict.liftOfSurjective hsurj y.toAlgHom hk)
    have hq : AlgPoint.precomp φ.rangeRestrict q = y := by
      ext u
      exact AlgHom.liftOfSurjective_apply φ.rangeRestrict hsurj y.toAlgHom hk u
    have hqO : q ∈ Set.range (AlgPoint.precomp (S := F) ψ) := by
      rw [← hVO]
      change AlgPoint.precomp φ.rangeRestrict q ∈ V
      rw [hq]
      exact hyV
    obtain ⟨z, hz⟩ := hqO
    refine ⟨AlgPoint.precomp (Algebra.algHom F A L) z, ?_, ?_⟩
    · change z (algebraMap A L f) ≠ 0
      exact (IsLocalization.Away.algebraMap_isUnit f).map z.toAlgHom |>.ne_zero
    · rw [← hq, ← hz]
      ext u
      rfl
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · have hxr : x ∈ Set.range (AlgPoint.precomp (S := F) (Algebra.algHom F A L)) := by
        rw [AlgPoint.range_precomp_localization (Submonoid.powers f)]
        exact (AlgPoint.unit_powers_iff f x).mpr (isUnit_iff_ne_zero.mpr hx)
      obtain ⟨z, rfl⟩ := hxr
      change AlgPoint.precomp (S := F) ψ z ∈ AlgPoint.precomp φ.rangeRestrict ⁻¹' V
      rw [hVO]
      exact ⟨z, rfl⟩
    · intro u hu
      change x (φ u) = 0
      rw [hu]
      exact map_zero x.toAlgHom

section Generic

variable {B A K : Type u} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A]
    [Algebra B A] [FaithfulSMul B A] [Field K] [Algebra B K]

/-- Smoothness after a field extension of the generic fibre suffices to find a smooth
principal open of the source. -/
theorem exists_smooth_away_of_smooth_generic [Algebra.FinitePresentation B A]
    [FaithfulSMul B K] (h : Algebra.Smooth K (K ⊗[B] A)) :
    ∃ f : A, f ≠ 0 ∧ Algebra.Smooth B (Localization.Away f) := by
  let L := FractionRing B
  let := FractionRing.liftAlgebra B K
  let S := L ⊗[B] A
  have : Algebra.Smooth K (K ⊗[L] S) :=
    .of_equiv (Algebra.TensorProduct.cancelBaseChange B L K K A).symm
  have : Algebra.Smooth L S := .of_smooth_tensorProduct_of_faithfullyFlat K
  have : Algebra.FormallySmooth B L := .of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallySmooth B S := .comp B L S
  let : Algebra A S := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors B)
  have : IsLocalization M S := (Algebra.isLocalization_iff_isPushout (nonZeroDivisors B) L).mpr
    (Algebra.IsPushout.symm (by infer_instance : Algebra.IsPushout B L A S))
  have hM : M ≤ (⊥ : Ideal A).primeCompl := by
    rw [Ideal.primeCompl_bot]
    exact Submonoid.map_le_iff_le_comap.mpr (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
      _ (FaithfulSMul.algebraMap_injective B A))
  let Q := Localization.AtPrime (⊥ : Ideal A)
  let q : S →ₐ[A] Q := IsLocalization.liftAlgHom (M := M) (f := Algebra.ofId A Q)
    (fun m => IsLocalization.map_units Q ⟨m.val, hM m.property⟩)
  algebraize [q.toRingHom]
  have : IsScalarTower B S Q := .to₁₃₄ _ A _ _
  have : IsLocalization ((⊥ : Ideal A).primeCompl.map (algebraMap A S)) Q :=
    IsLocalization.isLocalization_of_submonoid_le S Q M _ hM
  have : Algebra.FormallySmooth S Q :=
    .of_isLocalization ((⊥ : Ideal A).primeCompl.map (algebraMap A S))
  have : Algebra.IsSmoothAt B (⊥ : Ideal A) := Algebra.FormallySmooth.comp B S Q
  obtain ⟨f, hf, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth B (⊥ : Ideal A)
  exact ⟨f, by simpa using hf, hs⟩

end Generic

section Fibres

variable {F : Type u} [Field F] {C A : Type u} [CommRing C] [Algebra F C]
  [CommRing A] [Algebra F A]

/-- A lifting criterion on test algebras containing the algebraic closure. The condition on
`p` says it belongs to the fibre of `g` modulo the square-zero ideal. -/
theorem exists_smooth_away_of_fibre_lifts [IsDomain A] [Algebra.FiniteType F A]
    [Algebra.FiniteType F C] (φ : C →ₐ[F] A)
    (hlift : ∀ (D : Type u) [CommRing D] [Algebra F D] (_ : AlgebraicClosure F →ₐ[F] D)
      (I : Ideal D), I ^ 2 = ⊥ → ∀ (g : A →ₐ[F] D) (p : A →ₐ[F] D ⧸ I),
        (∀ c, p (φ c) = Ideal.Quotient.mk I (g (φ c))) →
        ∃ q : A →ₐ[F] D, (Ideal.Quotient.mkₐ F I).comp q = p ∧ ∀ c, q (φ c) = g (φ c)) :
    ∃ f : A, f ≠ 0 ∧ @Algebra.Smooth φ.range _ (Localization.Away f) _
      OreLocalization.instAlgebra := by
  let B := φ.range
  have : Algebra.FiniteType F B := Algebra.FiniteType.of_surjective φ.rangeRestrict
    φ.rangeRestrict_surjective
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing F B
  have : FaithfulSMul B A := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact Subtype.val_injective
  have : Algebra.FinitePresentation B A := Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType F B A)
  obtain ⟨K, _, _, _, s, hs⟩ : ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K)
      (_ : Algebra F K) (s : A →ₐ[F] K), Function.Injective s := by
    let K := AlgebraicClosure (FractionRing A)
    let f := (algebraMap (FractionRing A) K).comp (algebraMap A (FractionRing A))
    let := (f.comp (algebraMap F A)).toAlgebra
    exact ⟨K, inferInstance, inferInstance, inferInstance, { f with commutes' := fun _ => rfl },
      (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A _)⟩
  let := (s.comp B.val).toRingHom.toAlgebra
  have : IsScalarTower F B K := IsScalarTower.of_algebraMap_eq fun r => (s.commutes r).symm
  have : FaithfulSMul B K := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact hs.comp Subtype.val_injective
  refine exists_smooth_away_of_smooth_generic (B := B) (A := A) (K := K) ⟨?_, inferInstance⟩
  refine Algebra.FormallySmooth.of_comp_surjective fun D _ _ I hI f => ?_
  let := Algebra.compHom D (algebraMap B K)
  let := Algebra.compHom D (algebraMap F B)
  have : IsScalarTower B K D := .of_algebraMap_eq' rfl
  have : IsScalarTower F B D := .of_algebraMap_eq' rfl
  have : IsScalarTower F K D := .to₁₃₄ _ B _ _
  let g := (IsScalarTower.toAlgHom F K D).comp s
  let p := (AlgHom.liftEquiv B K A (D ⧸ I)).symm f
  have hgb (b : B) : g (algebraMap B A b) = algebraMap B D b := rfl
  obtain ⟨q, hq, hq'⟩ := hlift D ((IsScalarTower.toAlgHom F K D).comp IsAlgClosed.lift)
    I hI g (p.restrictScalars F) (fun c => by
      change p (algebraMap B A (φ.rangeRestrict c)) =
        Ideal.Quotient.mk I (g (algebraMap B A (φ.rangeRestrict c)))
      rw [p.commutes, hgb]
      rfl)
  let q' : A →ₐ[B] D := { q.toRingHom with
    commutes' := fun b => by
      obtain ⟨c, rfl⟩ := φ.rangeRestrict_surjective b
      exact (hq' c).trans (hgb (φ.rangeRestrict c)) }
  refine ⟨AlgHom.liftEquiv B K A D q', ?_⟩
  apply (AlgHom.liftEquiv B K A (D ⧸ I)).symm.injective
  ext a
  rw [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, AlgHom.liftEquiv_tmul, one_smul]
  exact DFunLike.congr_fun hq a

end Fibres

section Lifting

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {X : Over (Spec (CommRingCat.of F))}

/-- Smoothness of the stabilizer lifts two points in the same orbit fibre simultaneously
when a lift of one is already specified. The conjugator is given over the larger test. -/
theorem lift_orbit_fibre (a : SchemeAction G X) (v y : RationalPoint F X)
    (j : H ⟶ G) [IsAffine H.X.left] [Smooth H.X.hom]
    (hj : SubgroupFunctor.range j = a.stabilizer v)
    {D : Type u} [CommRing D] [Algebra F D] (I : Ideal D) (hI : I ^ 2 = ⊥)
    (w : ringTest F D ⟶ G.X) (hw : a.act w (toUnit _ ≫ v) = toUnit _ ≫ y)
    (g : ringTest F D ⟶ G.X) (p : ringTest F (D ⧸ I) ⟶ G.X)
    (hp : p ≫ TorusFixedOrbit.orbitMap a y =
      (ringTestMap F (Ideal.Quotient.mkₐ F I) ≫ g) ≫ TorusFixedOrbit.orbitMap a y) :
    ∃ q : ringTest F D ⟶ G.X, ringTestMap F (Ideal.Quotient.mkₐ F I) ≫ q = p ∧
      q ≫ TorusFixedOrbit.orbitMap a y = g ≫ TorusFixedOrbit.orbitMap a y := by
  let r := ringTestMap F (Ideal.Quotient.mkₐ F I)
  have hw' : a.act (r ≫ w) (toUnit _ ≫ v) = toUnit _ ≫ y := by
    have e := congrArg (r ≫ ·) hw
    rw [a.naturality, comp_toUnit_assoc, comp_toUnit_assoc] at e
    exact e
  have hm : (r ≫ (g * w))⁻¹ * (p * (r ≫ w)) ∈ (SubgroupFunctor.range j).carrier _ := by
    rw [hj, SchemeAction.mem_stabilizer, a.act_mul, a.act_mul, hw',
      ← TorusFixedOrbit.comp_orbitMap, hp, TorusFixedOrbit.comp_orbitMap]
    change a.act (r ≫ (g * w))⁻¹ (a.act (r ≫ g) (toUnit _ ≫ y)) = _
    rw [← hw', ← a.act_mul (r ≫ g) (r ≫ w), ← MonObj.comp_mul, ← a.act_mul, inv_mul_cancel, a.act_one]
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hm
  have := smooth_affineCoordinateRing F H.X
  obtain ⟨b, hb⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, hI⟩
    (affineSchemePointEquiv F H.X (D ⧸ I) t).toAlgHom
  let s : ringTest F D ⟶ H.X := (affineSchemePointEquiv F H.X D).symm (AlgPoint.ofAlgHom b)
  have hs : r ≫ s = t := by
    apply (affineSchemePointEquiv F H.X (D ⧸ I)).injective
    change affineSchemePointEquiv _ _ _ (RingPoint.changeRing (Ideal.Quotient.mkₐ F I)
      ((affineSchemePointEquiv F H.X D).symm (AlgPoint.ofAlgHom b))) = _
    rw [affineSchemePointEquiv_changeRing, Equiv.apply_symm_apply]
    exact hb
  have hfix : a.act (s ≫ j.hom.hom) (toUnit _ ≫ v) = toUnit _ ≫ v := by
    have hmem : s ≫ j.hom.hom ∈ (SubgroupFunctor.range j).carrier _ :=
      SubgroupFunctor.mem_range.mpr ⟨s, rfl⟩
    rw [hj] at hmem
    exact hmem
  refine ⟨(g * w) * (s ≫ j.hom.hom) * w⁻¹, ?_, ?_⟩
  · change r ≫ _ = _
    rw [MonObj.comp_mul, GrpObj.comp_inv, MonObj.comp_mul, ← Category.assoc r s,
      hs, ht, mul_inv_cancel_left, mul_inv_cancel_right]
  · rw [TorusFixedOrbit.comp_orbitMap, TorusFixedOrbit.comp_orbitMap, ← hw,
      ← a.act_mul, inv_mul_cancel_right, a.act_mul, hfix, a.act_mul]

end Lifting

section Patch

open TorusFixedOrbit

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {X : Over (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine X.left]

/-- A smooth stabilizer of one representative gives a smooth principal open over the image
algebra of the orbit map of every geometrically conjugate rational point. -/
theorem smooth_away_orbitMap [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType X.hom]
    (hG : IsConnectedReductive G) (a : SchemeAction G X) (v y : RationalPoint F X)
    (j : H ⟶ G) [IsAffine H.X.left] [Smooth H.X.hom]
    (hj : SubgroupFunctor.range j = a.stabilizer v) (hy : y ∈ geometricOrbit a v) :
    ∃ f : AffineCoordinateRing F G.X, f ≠ 0 ∧
      @Algebra.Smooth (affineCoordinatePullback F (orbitMap a y)).range _
        (Localization.Away f) _ OreLocalization.instAlgebra := by
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsIntegral G.X.left := CharacterLatticeProof.isIntegral_of_smooth F G.X.hom
  let : IsDomain (AffineCoordinateRing F G.X) := inferInstanceAs (IsDomain Γ(G.X.left, ⊤))
  have : Algebra.FiniteType F (AffineCoordinateRing F G.X) :=
    (affineCoordinate_finiteType_iff F G.X).mpr inferInstance
  have : Algebra.FiniteType F (AffineCoordinateRing F X) :=
    (affineCoordinate_finiteType_iff F X).mpr inferInstance
  apply exists_smooth_away_of_fibre_lifts (affineCoordinatePullback F (orbitMap a y))
  intro D _ _ i I hI g p hp
  obtain ⟨w, hw⟩ := hy
  let w' := ringTestMap F i ≫ w
  have hw' : a.act w' (toUnit _ ≫ v) = toUnit _ ≫ y := by
    have e := congrArg (ringTestMap F i ≫ ·) hw.symm
    rw [a.naturality, comp_toUnit_assoc, comp_toUnit_assoc] at e
    exact e
  let g' := (affineSchemePointEquiv F G.X D).symm (AlgPoint.ofAlgHom g)
  let p' := (affineSchemePointEquiv F G.X (D ⧸ I)).symm (AlgPoint.ofAlgHom p)
  let r := Ideal.Quotient.mkₐ F I
  have hp' : p' ≫ orbitMap a y = RingPoint.changeRing r g' ≫ orbitMap a y := by
    apply (affineSchemePointEquiv F X (D ⧸ I)).injective
    rw [affineSchemePointEquiv_natural F _ _ p',
      affineSchemePointEquiv_natural F _ _ (RingPoint.changeRing r g'),
      affineSchemePointEquiv_changeRing]
    dsimp only [p', g']
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact AlgPoint.ext hp
  obtain ⟨q, hq, he⟩ := lift_orbit_fibre a v y j hj I hI w' hw' g' p' hp'
  refine ⟨(affineSchemePointEquiv F G.X D q).toAlgHom, ?_, ?_⟩
  · have e := affineSchemePointEquiv_changeRing F G.X D (D ⧸ I) r q
    change RingPoint.changeRing r q = p' at hq
    rw [hq, show affineSchemePointEquiv F G.X (D ⧸ I) p' = AlgPoint.ofAlgHom p from
      Equiv.apply_symm_apply _ _] at e
    exact e.symm
  · have e := congrArg (affineSchemePointEquiv F X D) he
    rw [affineSchemePointEquiv_natural F _ _ q, affineSchemePointEquiv_natural F _ _ g',
      show affineSchemePointEquiv F G.X D g' = AlgPoint.ofAlgHom g from
        Equiv.apply_symm_apply _ _] at e
    exact fun c => congrArg (fun z => z c) e

end Patch

section Closed

open TorusFixedOrbit

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {X : Over (Spec (CommRingCat.of F))} [IsAffine X.left]

/-- A geometrically conjugate limit point lies in the rational orbit if the orbit map
through that limit point has an open patch. -/
theorem mem_range_of_orbit_patch (hG : IsConnectedReductive G) (a : SchemeAction G X)
    (v y : RationalPoint F X) (hy : y ∈ geometricOrbit a v)
    (hc : y ∈ @closure _ (rationalPointTopology F X)
      (Set.range fun g : rationalPoints G => a.act g v))
    (hp : HasOrbitPatch (affineCoordinatePullback F (orbitMap a y))) :
    y ∈ Set.range fun g : rationalPoints G => a.act g v := by
  let _ : TopologicalSpace (RationalPoint F X) := rationalPointTopology F X
  have : Infinite F := by
    let _ := Langlands.LocalGalois.localNormedField F
    infer_instance
  let φ := affineCoordinatePullback F (orbitMap a y)
  let e := affineRationalPointHomeomorph F X
  have he : ∀ g : rationalPoints G, e (a.act g y) =
      AlgPoint.precomp φ (affineSchemePointEquiv F G.X F (rationalPointEquiv F G.X g)) := by
    intro g
    rw [← rational_comp_orbitMap, affineRationalPointHomeomorph_apply]
    exact affineRationalPoint_natural F _ g
  obtain ⟨f, hf, V, hV, hVeq⟩ := hp
  obtain ⟨b, hb⟩ := SimultaneousTransfer.exists_eval_ne_zero hG f hf
  have hbV : e (a.act b y) ∈ V ∩ {z | ∀ u, φ u = 0 → z u = 0} := by
    rw [hVeq, he]
    exact ⟨_, hb, rfl⟩
  obtain ⟨_, hz, g, rfl⟩ := mem_closure_iff.mp hc _
    ((hV.preimage e.continuous).preimage (continuous_act a b)) hbV.1
  have hzV : e (a.act b (a.act g v)) ∈ V ∩ {z | ∀ u, φ u = 0 → z u = 0} := by
    refine ⟨hz, fun u hu => ?_⟩
    rw [affineRationalPointHomeomorph_apply]
    exact eval_eq_zero_of_mem_geometricOrbit a
      (act_mem_geometricOrbit (act_mem_geometricOrbit (mem_geometricOrbit_symm hy) g) b) u hu
  rw [hVeq] at hzV
  obtain ⟨p, -, hp'⟩ := hzV
  let k : rationalPoints G := (rationalPointEquiv F G.X).symm
    ((affineSchemePointEquiv F G.X F).symm p)
  have hk : e (a.act k y) = e (a.act b (a.act g v)) := by
    rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hp']
  refine ⟨k⁻¹ * (b * g), ?_⟩
  change a.act (k⁻¹ * (b * g)) v = y
  rw [a.act_mul, a.act_mul, ← e.injective hk, ← a.act_mul, inv_mul_cancel, a.act_one]

/-- If the full stabilizer is a maximal torus, the rational orbit is closed over a
nonarchimedean local field of either characteristic. -/
theorem isClosed_range_of_torus_stabilizer [LocallyOfFiniteType X.hom]
    (hG : IsConnectedReductive G) (a : SchemeAction G X) (v : RationalPoint F X)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (j : T.toGrp ⟶ G)
    (hj : IsMaximalTorus j) (hs : SubgroupFunctor.range j = a.stabilizer v) :
    @IsClosed (RationalPoint F X) (rationalPointTopology F X)
      (Set.range fun g : rationalPoints G => a.act g v) := by
  let _ : TopologicalSpace (RationalPoint F X) := rationalPointTopology F X
  have : IsClosedImmersion j.hom.hom.left := hj.2.1
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom j.hom.hom.left
  have : Smooth T.toGrp.X.hom := hj.1.smooth
  have hclosed := isClosed_geometricOrbit hG a hj v (by
    intro Z t
    have ht : t ≫ j.hom.hom ∈ (SubgroupFunctor.range j).carrier Z :=
      SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩
    rw [hs] at ht
    exact ht)
  have hsub : (Set.range fun g : rationalPoints G => a.act g v) ⊆ geometricOrbit a v := by
    rintro _ ⟨g, rfl⟩
    exact act_mem_geometricOrbit (self_mem_geometricOrbit a v) g
  apply isClosed_of_closure_subset
  intro y hc
  have hy := closure_minimal hsub hclosed hc
  exact mem_range_of_orbit_patch hG a v y hy hc
    (HasOrbitPatch.of_smooth_away _ (smooth_away_orbitMap hG a v y j hs hy))

end Closed

open MulAction
open scoped GroupScheme.Lie.FieldLie

attribute [local instance] actualDescentLieTop

/-- Closedness in the module topology for a Lie vector whose full centralizer is a maximal
torus. -/
theorem torusCentralizerClosed : TorusCentralizerClosedStatement.{u} := by
  intro F _ _ _ _ G _ _ _ hG x T j hj hrep
  let c := Lie.finiteCoordinates G
  let ρ := Lie.adjointRepresentation c
  let X := MatrixRepresentation.coefficientSpace
    (Fin (Module.finrank F (Additive (lieKernel G F)))) (CommRingCat.of F)
  let _ : TopologicalSpace (RationalPoint F X) := rationalPointTopology F X
  have : LocallyOfFiniteType X.hom :=
    inferInstanceAs (LocallyOfFiniteType (AffineSpace (ULift.{u}
      (Fin (Module.finrank F (Additive (lieKernel G F))))) (Spec (CommRingCat.of F)) ↘ _))
  have hs : SubgroupFunctor.range j = ρ.schemeAction.stabilizer (liePoint G x) :=
    hrep.2.trans (Lie.elementCentralizer_eq_adjointRepresentation_stabilizer c x.toMul)
  have hclosed := isClosed_range_of_torus_stabilizer hG ρ.schemeAction (liePoint G x) j hj hs
  have hcont : Continuous (liePoint G) :=
    (continuous_constantCoefficientPoint _).comp
      (IsModuleTopology.continuous_of_linearMap (Lie.coordinateEquiv c F).toLinearMap)
  have horbit : orbit (rationalPoints G) x =
      liePoint G ⁻¹' Set.range fun g : rationalPoints G => ρ.schemeAction.act g (liePoint G x) := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, act_liePoint G g x⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, liePoint_injective G ((act_liePoint G g x).symm.trans hg)⟩
  rw [horbit]
  exact hclosed.preimage hcont

end Langlands.Endoscopy.Weighted.RationalLie
