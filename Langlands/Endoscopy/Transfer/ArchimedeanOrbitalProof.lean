import Langlands.Endoscopy.Transfer.Archimedean
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.OrbitIntegrable
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjection
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.StableConvergence
import Langlands.TraceFormula.TwistedSupportCompact

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

-- The localization argument of RationalClassOpen with smooth openness over a complete field.
private theorem smoothImage (F : Type u) [RCLike F] {A C : Type u}
    [CommRing A] [IsDomain A] [Algebra F A] [Algebra.FiniteType F A]
    [CommRing C] [Algebra F C] [Algebra.FiniteType F C] (φ : C →ₐ[F] A) :
    ∃ f : A, f ≠ 0 ∧ ∃ V : Set (AlgPoint F C F), IsOpen V ∧
      V ∩ {y | ∀ u, φ u = 0 → y u = 0} = AlgPoint.precomp φ '' {x | x f ≠ 0} := by
  let B := φ.range
  have hsurj : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
  have : Algebra.FiniteType F B := Algebra.FiniteType.of_surjective φ.rangeRestrict hsurj
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing F B
  have : FaithfulSMul B A := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact Subtype.val_injective
  obtain ⟨f, hf0, hs⟩ := exists_smooth_away_of_charZero (K := F) (A := A) (B := B)
  let L := Localization.Away f
  let ψ : B →ₐ[F] L := (Algebra.algHom F A L).comp B.val
  have hψ : (ψ : B →+* L).Smooth := by
    have h := (@RingHom.smooth_algebraMap B L _ _ OreLocalization.instAlgebra).mpr hs
    convert h using 1
    ext b
    change algebraMap A L (b : A) = _
    rw [@IsScalarTower.algebraMap_apply B A L _ _ _ _ OreLocalization.instAlgebra]
    rfl
  have hO : IsOpen (Set.range (AlgPoint.precomp (S := F) ψ)) :=
    (SubmersiveOpen.isOpenMap_precomp_of_smooth ψ hψ).isOpen_range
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
      have hzO : AlgPoint.precomp (S := F) ψ z ∈ AlgPoint.precomp φ.rangeRestrict ⁻¹' V := by
        rw [hVO]
        exact ⟨z, rfl⟩
      exact hzO
    · intro u hu
      change x (φ u) = 0
      rw [hu]
      exact map_zero x.toAlgHom

variable {F : Type u} [RCLike F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

private theorem rationalOpen (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G) :
    ∃ U : Set (rationalPoints G), IsOpen U ∧
      U ∩ geometricClass θ p = Set.range fun x => (rationalTwist θ).conj x p := by
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsIntegral G.X.left := CharacterLatticeProof.isIntegral_of_smooth F G.X.hom
  let : IsDomain (AffineCoordinateRing F G.X) := inferInstanceAs (IsDomain Γ(G.X.left, ⊤))
  have : Algebra.FiniteType F (AffineCoordinateRing F G.X) :=
    (affineCoordinate_finiteType_iff F G.X).mpr inferInstance
  obtain ⟨f, hf0, V, hV, hVeq⟩ :=
    smoothImage F (affineCoordinatePullback F (twistedOrbitMap θ p))
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero hG f hf0
  let e := affineRationalPointHomeomorph F G.X
  refine ⟨⋃ x, (rationalTwist θ).conj x ⁻¹' (e ⁻¹' V),
    ?_, ?_⟩
  · refine isOpen_iUnion fun x => (hV.preimage e.continuous).preimage ?_
    change Continuous fun y : rationalPoints G => x⁻¹ * y * rationalPoints.mapEquiv θ x
    exact (continuous_const.mul continuous_id).mul continuous_const
  refine iUnion_preimage_inter_eq_range (rationalTwist θ) p _ _
    (fun x y hy => conj_mem_geometricClass θ p x y hy) (self_mem_geometricClass θ p)
    (fun y hyV hyY => exists_conj_eq_of_mem θ p V _ hVeq y hyV hyY) x₀ ?_
  change e ((rationalTwist θ).conj x₀ p) ∈ V
  rw [affineRationalPointHomeomorph_conj]
  have h : AlgPoint.precomp (affineCoordinatePullback F (twistedOrbitMap θ p)) (e x₀) ∈
      V ∩ {z | ∀ u, affineCoordinatePullback F (twistedOrbitMap θ p) u = 0 → z u = 0} := by
    rw [hVeq]
    exact ⟨e x₀, hx₀, rfl⟩
  exact h.1

-- Descend the closed geometric orbit along the integral map from the algebraic closure.
open GaloisPointComparison in
private theorem geometricClosed (hG : IsConnectedReductive G) (θ : G ≅ G)
    (hθ : FiniteGeometricOuterOrder θ) (p : rationalPoints G) (hp : TwistedSemisimple θ p) :
    IsClosed (geometricClass θ p) := by
  have h := twistedClassZariskiClosed
  let bm := toAlgebraicClosure F
  let b := GroupScheme.baseChange bm
  let G' := b.obj G
  have : IsAffineHom G'.X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom bm))
  have : IsAffine G'.X.left := inferInstanceAs (IsAffine (pullback G.X.hom bm))
  have : LocallyOfFiniteType G'.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom bm))
  let e := GaloisPointComparison.rationalExtend F (AlgebraicClosure F) G
  have hadj : (b.mapIso (adjointAt θ p)).hom = (adjointAt (b.mapIso θ) (e p)).hom := by
    simp only [adjointAt, Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp]
    rw [baseChange_innerIso_hom, rationalExtend_eq_baseChangeBasePoint]
  obtain ⟨Z, hZ, hZp⟩ := h (AlgebraicClosure F) G' hG.baseChange_toAlgebraicClosure
    (b.mapIso θ) hθ (e p) (by
      obtain ⟨B, T, i, j, hij, e', d, h1, h2⟩ := hp
      exact ⟨B, T, i, j, hij, e', d, hadj ▸ h1, hadj ▸ h2⟩)
  have hclosed : IsClosedMap (pullback.fst G.X.hom bm) := by
    have : IsIntegralHom bm :=
      IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
    exact Scheme.Hom.isClosedMap _
  have key : geometricClass θ p =
      {y | y.left (IsLocalRing.closedPoint F) ∈ pullback.fst G.X.hom bm '' Z} := by
    ext y
    change (∃ g, e y = _) ↔ _
    rw [← hZp (e y)]
    constructor
    · intro hy
      refine ⟨_, hy, ?_⟩
      refine (congrArg (fun f => f (IsLocalRing.closedPoint (AlgebraicClosure F)))
        (GaloisPointComparison.rationalExtend_fst F (AlgebraicClosure F) G y)).trans ?_
      exact (Scheme.Hom.comp_apply _ _ _).trans
        (congrArg y.left (Subsingleton.elim (α := ↥(Spec (CommRingCat.of F))) _ _))
    · rintro ⟨z, hz, hzy⟩
      rwa [← eq_rationalExtend_of_fst_eq F (AlgebraicClosure F) G y z hzy]
  rw [key]
  exact isClosed_setOf_rationalPoint_mem F G.X _ (hclosed Z hZ)

private theorem twistTopology (θ : G ≅ G) : (rationalTwist θ).IsTopological :=
  Langlands.Endoscopy.TwistedSpace.ofAut_isTopological
    { toMulEquiv := rationalPoints.mapEquiv θ
      continuous_toFun := continuous_rationalPointMap F θ.hom.hom.hom
      continuous_invFun := continuous_rationalPointMap F θ.inv.hom.hom }

private theorem proper (hG : IsConnectedReductive G) (θ : G ≅ G)
    (hθ : FiniteGeometricOuterOrder θ) (p : rationalPoints G) (hp : TwistedSemisimple θ p)
    {Z : Subgroup (rationalPoints G)} (h : Z ≤ (rationalTwist θ).centralizer p)
    (fin : Finite (LeftQuotient (Z.subgroupOf ((rationalTwist θ).centralizer p)))) :
    IsProperMap (cosetOrbit (rationalTwist θ) p h) := by
  have : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  exact TwistedSpace.isProperMap_cosetOrbit_of_isClosed (rationalTwist θ) (twistTopology θ)
    p h fin (isClosed_range_conj_of_geometricClass θ p (geometricClosed hG θ hθ p hp)
      (rationalOpen hG θ))

private theorem self_finite {A : Type u} [Group A] (Z : Subgroup A) :
    Finite (LeftQuotient (Z.subgroupOf Z)) := by
  apply Finite.of_surjective (fun _ : Unit => (Quotient.mk _ (1 : Z) : LeftQuotient (Z.subgroupOf Z)))
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    refine ⟨(), Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    simp

private theorem converges {α : G ≅ G} (hG : IsConnectedReductive G)
    (hα : FiniteGeometricOuterOrder α) (D : Measures α) (p : Regular α)
    (χ : rationalPoints G →* ℂˣ) (hχ : Continuous fun x => (χ x : ℂ))
    (f : rationalPoints G → ℂ) (hf : Continuous f)
    (K : Set (rationalPoints G)) (hc : IsCompact K)
    (hs : ∀ x, f ((rationalTwist α).conj x p.val) ≠ 0 → (rationalTwist α).conj x p.val ∈ K) :
    Integrable (weightedOrbit (rationalTwist α) p.val le_rfl χ f) (D.orbit p).ν := by
  have : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have hπ := proper hG α hα p.val p.property.some.semisimple le_rfl (self_finite _)
  unfold weightedOrbit
  split
  · refine orbitIntegrable _ D.dg (D.orbit p) _ hπ _ ?_ ⟨K, hc, ?_⟩
    · exact hχ.mul (hf.comp (hπ.continuous.comp continuous_quotient_mk'))
    · intro q
      induction q using Quotient.inductionOn with
      | _ x =>
        change (χ x : ℂ) * f ((rationalTwist α).conj x p.val) ≠ 0 → _
        exact fun hx => hs x (right_ne_zero_of_mul hx)
  · exact integrable_zero _ _ _

variable {H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)]

private theorem compactLift [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    (S : StableData E) (p : Regular φ) (g : auxiliaryTests S W) :
    ∃ L : Set (rationalPoints J), IsCompact L ∧ ∀ x, g.val ((rationalTwist φ).conj x p.val) ≠ 0 →
      (rationalTwist φ).conj x p.val ∈ L := by
  have : T2Space (rationalPoints H) := rationalPoint_t2Space F H
  have : LocallyCompactSpace (rationalPoints H) := rationalPoint_locallyCompactSpace F H
  have : LocallyCompactSpace (rationalPoints J) := rationalPoint_locallyCompactSpace F J
  obtain ⟨P⟩ := auxiliaryProjection H J θ φ E p
  obtain ⟨-, -, ⟨e⟩⟩ := schemeCentralizer H θ _ P.Z P.i P.represents
  have hπ := proper E.downstairs.isConnectedReductive θ E.innerDown.finiteGeometricOuterOrder
    (E.project p.val) P.semisimple P.le (Finite.of_equiv _ e.symm)
  obtain ⟨K, hK, hs⟩ := g.property.2.2
  have hq := leftQuotient_isOpenQuotientMap (neutralPoints P.i)
  have he := MonoidHom.isOpenMap_of_sigmaCompact E.project E.project_surjective
    (continuous_rationalPointMap F E.π.hom.hom)
  obtain ⟨L, hL, cover⟩ := TraceFormula.exists_isCompact_subset_image_of_isOpenMap
    (hq.isOpenMap.comp he) (hq.surjective.comp E.project_surjective) (hπ.isCompact_preimage hK)
  have hcont : Continuous fun x => (rationalTwist φ).conj x p.val := by
    change Continuous fun x : rationalPoints J => x⁻¹ * p.val * rationalPoints.map φ.hom x
    exact (continuous_inv.mul continuous_const).mul (continuous_rationalPointMap F φ.hom.hom.hom)
  refine ⟨_, hL.image hcont, fun x hx => ?_⟩
  have hx' := hs _ hx
  rw [E.project_conj] at hx'
  obtain ⟨y, hy, heq⟩ := cover (a := leftQuotientMap (neutralPoints P.i) (E.project x)) hx'
  refine ⟨y, hy, ?_⟩
  have hm : E.project (x * y⁻¹) ∈ neutralPoints P.i := by
    rw [map_mul, map_inv]
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
  have ht := P.fixes _ hm
  simpa only [← TwistedSpace.conj_mul, inv_mul_cancel_right] using
    (congrArg ((rationalTwist φ).conj y) ht).symm

omit [LocallyOfFiniteType H.X.hom] in
private theorem integralTranslate (S : StableData E) (coh : S.Coherent)
    (p q : Regular φ) (c : rationalPoints E.C.toGrp) (x : rationalPoints J)
    (hx : E.includeCenter c * (rationalTwist φ).conj x p.val = q.val)
    (g : auxiliaryTests S W) :
    twistedOrbitalIntegral (rationalPoints.mapEquiv φ) q.val (S.orbit q) 1 g.val =
      ((S.χ c)⁻¹ : ℂˣ).val *
        twistedOrbitalIntegral (rationalPoints.mapEquiv φ) p.val (S.orbit p) 1 g.val := by
  have : LocallyCompactSpace (rationalPoints J) := rationalPoint_locallyCompactSpace F J
  obtain ⟨e, he, hm⟩ := coh p q c x hx
  obtain ⟨u, hu, _, hp⟩ := conjugateMeasure _ _ _ (S.orbit q).closed x⁻¹ e
    (by simpa only [inv_inv] using he) S.dg (S.orbit p).dh (S.orbit q).dh hm
    (S.orbit p).ν (S.orbit p).compat
  let R := fun t : Regular φ => weightedOrbit (rationalTwist φ) t.val le_rfl 1 g.val
  have eval (t : Regular φ) (y : rationalPoints J) :
      R t (Quotient.mk _ y) = g.val ((rationalTwist φ).conj y t.val) := by
    have h : (rationalTwist φ).centralizer t.val ≤ (1 : rationalPoints J →* ℂˣ).ker :=
      fun _ _ => rfl
    dsimp [R, weightedOrbit]
    rw [dite_eq_left h]
    change (1 : ℂ) * _ = _
    exact one_mul _
  have hR (z : LeftQuotient ((rationalTwist φ).centralizer p.val)) :
      R q (u z) = ((S.χ c)⁻¹ : ℂˣ).val * R p z := by
    induction z using Quotient.inductionOn with
    | _ y =>
      have hc (a b : rationalPoints J) :
          (rationalTwist φ).conj a (E.includeCenter c * b) =
            E.includeCenter c * (rationalTwist φ).conj a b := by
        change a⁻¹ * (_ * b) * rationalPoints.map φ.hom a =
          _ * (a⁻¹ * b * rationalPoints.map φ.hom a)
        rw [← mul_assoc, Subgroup.mem_center_iff.mp (E.central.map_mem_center c)]
        simp only [mul_assoc]
      rw [hu, eval, eval, ← hx, hc, ← TwistedSpace.conj_mul, mul_inv_cancel_left, g.property.2.1]
  refine (MeasurePreserving.integral_comp' (f := u.toMeasurableEquiv)
    (hp _ (S.orbit q).compat) (R q)).symm.trans ?_
  change (∫ z, R q (u z) ∂(S.orbit p).ν) = _
  simp_rw [hR]
  exact integral_const_mul _ _

/-- Absolute convergence and stable covariance for the full stabilizers. -/
theorem orbitalIntegrals : OrbitalStatement.{u} := by
  constructor
  · intro F _ G _ _ _ V _ _ _ _ _ α D p f
    exact converges D.reductive D.finiteOrder D.toMeasures p D.ω D.continuous f.val
      f.contMDiff.continuous (tsupport f.val) f.hasCompactSupport
      (fun _ hx => subset_tsupport _ hx)
  intro F _ H J _ _ _ _ _ _ W _ _ _ _ _ θ φ E S
  constructor
  · intro p g
    obtain ⟨L, hL, hs⟩ := compactLift S p g
    exact converges E.upstairs.isConnectedReductive E.innerUp.finiteGeometricOuterOrder
      S.toMeasures p 1 continuous_const g.val g.property.1.continuous L hL hs
  · intro coh p q R T c hpq g
    unfold stableOrbitalIntegral
    rw [Finset.mul_sum]
    exact R.sum_translate T E c hpq _ _ (fun t r x hx => integralTranslate S coh r t c x hx g)

end Langlands.Endoscopy.Transfer.Archimedean
