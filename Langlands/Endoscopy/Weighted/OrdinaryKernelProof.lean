import Langlands.Endoscopy.Weighted.OrdinaryKernel
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof
import Langlands.Endoscopy.LocalDuality.TorusRestrictionTheorem

/-! # Rational Lie classes in the cocharacter coinvariants of the centralizer -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois RationalLie StableOrbit LocalDuality TwistedConjugacy
open Representation Multiplicative
open scoped CategoryTheory.MonObj

universe u v w

section Coinvariants

variable {Γ : Type u} [Group Γ] {V : Type v} [AddCommGroup V] {W : Type w} [AddCommGroup W]
  {ρ : Representation ℤ Γ V} {τ : Representation ℤ Γ W}

/-- Right exactness of coinvariants: for a surjective intertwiner the kernel of
the induced map on coinvariants is the image of its kernel. -/
theorem coinvariants_map_eq_zero_iff (φ : IntertwiningMap ρ τ) (hφ : Function.Surjective φ)
    (δ : Coinvariants ρ) :
    Coinvariants.map ρ τ φ δ = 0 ↔
      ∃ y ∈ LinearMap.ker φ.toLinearMap, Coinvariants.mk ρ y = δ := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective ρ δ
    rw [Coinvariants.map_mk, Coinvariants.mk_eq_zero] at h
    have hle : Coinvariants.ker τ ≤ (Coinvariants.ker ρ).map φ.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨g, n⟩, rfl⟩
      obtain ⟨m, rfl⟩ := hφ n
      refine ⟨ρ g m - m, Coinvariants.sub_mem_ker g m, ?_⟩
      change φ (ρ g m - m) = τ g (φ m) - φ m
      rw [map_sub, φ.isIntertwining]
    obtain ⟨k, hk, hkφ⟩ := hle h
    refine ⟨y - k, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hkφ]
      exact sub_self _
    · rw [Coinvariants.mk_eq_iff, sub_sub_cancel_left]
      exact Submodule.neg_mem _ hk
  · rintro ⟨y, hy, rfl⟩
    rw [LinearMap.mem_ker] at hy
    change Coinvariants.mk τ (φ.toLinearMap y) = 0
    rw [hy, map_zero]

/-- A torsion class is killed by the restricted map exactly when it is killed
on the full coinvariants. -/
theorem torsionMap_eq_one_iff (φ : IntertwiningMap ρ τ)
    (t : Multiplicative (TorsionCoinvariants ρ)) :
    torsionMap φ t = 1 ↔ Coinvariants.map ρ τ φ (toAdd t).val = 0 := by
  constructor
  · intro h
    exact congrArg (fun s : Multiplicative (TorsionCoinvariants τ) => (toAdd s).val) h
  · intro h
    apply Multiplicative.toAdd.injective
    exact Subtype.ext h

end Coinvariants

section Torus

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)

/-- The map induced by a morphism from the torus, after the comparison of the
torus classes with the classes of the torus as a reductive group, is the map
induced by the cocharacter map to the algebraic fundamental group. -/
theorem reductiveClassesMap_torusToReductive (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (t : TorusClasses F K T) :
    reductiveClassesMap F K hT.isConnectedReductive_of_fieldSplitting hG i
        (torusToReductive F K T hT t) =
      torsionMap (torusFundamentalMap F K T hT G hG i) t := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact LinearMap.congr_fun (Coinvariants.map_comp _ _ _) (toAdd t).val

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The image of a torus class in a quasi-split group is neutral exactly when
its normalized class is killed by the cocharacter map to the algebraic
fundamental group. -/
theorem schemeH1Map_neutral_iff (M : GroupScheme (Spec (CommRingCat.of F)))
    (hM : IsQuasiSplit M) (j : T.toGrp ⟶ M) (d : TorusH1 F K T ≃* TorusClasses F K T)
    (hd : IsTorusClassMap F K T d) (y : TorusH1 F K T) :
    (schemeH1Map F K j y).val = neutral _ _ ↔
      torsionMap (torusFundamentalMap F K T hT M hM.isConnectedReductive j) (d y) = 1 := by
  obtain ⟨hRI, htor⟩ := reductiveInvariant_holds.{u} F K
  have hT' := hT.isConnectedReductive_of_fieldSplitting
  have hMr := hM.isConnectedReductive
  obtain ⟨-, -, ⟨dM, hdM, -⟩, hnorm⟩ := (reductiveDuality.{u} F K M hM).1
  have h1 := htor T hT d hd y
  have h2 := (hRI T.toGrp hT').2.2 M hMr j y _ h1
  have h3 : dM (schemeH1Map F K j y) =
      reductiveClassesMap F K hT' hMr j (torusToReductive F K T hT (d y)) :=
    ((hRI M hMr).1 (schemeH1Map F K j y)).unique (hdM _) h2
  rw [(hnorm dM hdM).1 (schemeH1Map F K j y), h3, reductiveClassesMap_torusToReductive]

end Torus

section Parametrization

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
  (x : Space M) {T : CommGroupScheme (Spec (CommRingCat.of F))} (j : T.toGrp ⟶ M)
  (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j)

/-- The centralizer isomorphism followed by `j` on geometric points is the
inclusion of the stabilizer. -/
theorem affinePointsTarget_centralizerEquiv (a : isotropy (Points K M) (extend K M x)) :
    affinePointsTarget T.toGrp j (CommAlgCat.of F K) (centralizerEquiv K M x j hj a) = a.val := by
  have h : ((centralizerEquiv K M x j hj).symm (centralizerEquiv K M x j hj a)).val =
      affinePointsTarget T.toGrp j (CommAlgCat.of F K) (centralizerEquiv K M x j hj a) := rfl
  rw [← h, MulEquiv.symm_apply_apply]

/-- Changing coefficients along the centralizer isomorphism and then along `j`
is the inclusion of the stabilizer in cohomology. -/
theorem schemeH1Map_mapContinuousH1 (k : LocallyConstantH1 (K ≃ₐ[F] K)
    (isotropy (Points K M) (extend K M x))) :
    (schemeH1Map F K j (mapContinuousH1 (centralizerEquiv K M x j hj).toMonoidHom
      (centralizerEquiv_smul K M x j hj) k)).val =
      includeH1 (Points K M) (extend K M x) k.val := by
  obtain ⟨c, -⟩ := k
  induction c using Quotient.inductionOn with
  | _ z =>
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ =>
      affinePointsTarget_centralizerEquiv K M x j hj (z.val σ)))

/-- Changing coefficients along a map and then along a left inverse of it, read
in the opposite order, is the identity on locally constant classes. -/
private theorem mapContinuousH1_leftInverse {Γ G H : Type*} [Group Γ] [TopologicalSpace Γ]
    [Group G] [Group H] [MulDistribMulAction Γ G] [MulDistribMulAction Γ H]
    (f : G →* H) (hf : ∀ (σ : Γ) g, f (σ • g) = σ • f g)
    (g : H →* G) (hg : ∀ (σ : Γ) h, g (σ • h) = σ • g h) (hfg : ∀ h, f (g h) = h)
    (c : LocallyConstantH1 Γ H) :
    mapContinuousH1 f hf (mapContinuousH1 g hg c) = c := by
  obtain ⟨c, hc⟩ := c
  apply Subtype.ext
  change mapH1 f hf (mapH1 g hg c) = c
  clear hc
  induction c using Quotient.inductionOn with
  | _ z => exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => hfg (z.val σ)))

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [Algebra.IsAlgebraic F K]
  (A : LieClassPoints (Points K M) (extend K M x))

/-- The torus classes of rational classes are exactly the torus classes that
become neutral in the cohomology of the ambient group. -/
theorem exists_classInvariant_iff (y : TorusH1 F K T) :
    (∃ c, classInvariant K M x j hj A c = y) ↔ (schemeH1Map F K j y).val = neutral _ _ := by
  have h := GaloisPoint.conjugate_isLocallyConstant F K M
  obtain ⟨p, hp⟩ := StableOrbit.parametrization (K ≃ₐ[F] K) (Points K M)
    (Additive (lieKernel M K)) (extend K M x) h
  let e := centralizerEquiv K M x j hj
  have he := centralizerEquiv_smul K M x j hj
  have hes : ∀ (σ : K ≃ₐ[F] K) t, e.symm (σ • t) = σ • e.symm t := by
    intro σ t
    apply e.injective
    rw [he, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  -- The invariant of a chosen transporter is the parametrizing class.
  have hinv (c : RationalClasses (Points K M) (extend K M x)) :
      invariant _ _ h (A.repr c) = (p c).val := by
    apply Subtype.ext
    exact (hp (A.repr c)).symm.trans (by rw [A.class_repr c])
  constructor
  · rintro ⟨c, rfl⟩
    change (schemeH1Map F K j (mapContinuousH1 e.toMonoidHom he
      (invariant _ _ h (A.repr c)))).val = _
    rw [schemeH1Map_mapContinuousH1, hinv]
    exact (p c).property
  · intro hy
    let k := mapContinuousH1 e.symm.toMonoidHom hes y
    have hk : includeH1 (Points K M) (extend K M x) k.val = neutral _ _ := by
      rw [← schemeH1Map_mapContinuousH1 K M x j hj k]
      rw [show mapContinuousH1 e.toMonoidHom he k = y from
        mapContinuousH1_leftInverse _ _ _ _ e.apply_symm_apply y]
      exact hy
    refine ⟨p.symm ⟨k, hk⟩, ?_⟩
    change mapContinuousH1 e.toMonoidHom he (invariant _ _ h (A.repr (p.symm ⟨k, hk⟩))) = y
    rw [hinv, p.apply_symm_apply]
    exact mapContinuousH1_leftInverse _ _ _ _ e.apply_symm_apply y

end Parametrization

/-- In cocharacter coinvariants of the centralizer, the ordinary classes of the
rational classes are exactly the torsion classes represented by coroot sums. -/
theorem ordinaryKernel : OrdinaryKernelStatement.{u} := by
  intro F K _ _ _ _ _ _ _ M _ _ _ hM x T hT j hj hmax I P hP d hd A δ
  have hMr := hM.isConnectedReductive
  obtain ⟨hsurj, hker⟩ := maximalTorusQuotient.{u} torusFundamental F K T hT M hMr j hmax
  let φ := torusFundamentalMap F K T hT M hMr j
  have hzero (δ : Coinvariants (torusAction F K T)) :
      Coinvariants.map _ _ φ δ = 0 ↔
        ∃ y ∈ P.corootSpan ℤ, Coinvariants.mk (torusAction F K T) y = δ := by
    rw [coinvariants_map_eq_zero_iff φ hsurj, hker P hP]
  constructor
  · rintro ⟨c, rfl⟩
    have hn := (exists_classInvariant_iff K M x j hj A _).mp ⟨c, rfl⟩
    rw [schemeH1Map_neutral_iff F K T hT M hM j d hd] at hn
    exact ⟨(toAdd (d (classInvariant K M x j hj A c))).property,
      (hzero _).mp ((torsionMap_eq_one_iff φ _).mp hn)⟩
  · rintro ⟨hδ, hQ⟩
    let t : TorusClasses F K T := ofAdd ⟨δ, hδ⟩
    have h1 : torsionMap φ t = 1 := (torsionMap_eq_one_iff φ t).mpr ((hzero δ).mpr hQ)
    have h2 : (schemeH1Map F K j (d.symm t)).val = neutral _ _ := by
      rw [schemeH1Map_neutral_iff F K T hT M hM j d hd, d.apply_symm_apply]
      exact h1
    obtain ⟨c, hc⟩ := (exists_classInvariant_iff K M x j hj A _).mpr h2
    refine ⟨c, ?_⟩
    rw [hc, d.apply_symm_apply]
    rfl

end Langlands.Endoscopy.Weighted.GeometricLie
