import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus
import Langlands.AlgebraicGeometry.PointTopology.SmoothOpenMapProof
import Langlands.AlgebraicGeometry.PointTopology.Localization
import Langlands.AlgebraicGeometry.PointTopology.AffineProofs
import Langlands.AlgebraicGeometry.PointTopology.AffineProductRingTopologyProof
import Langlands.Endoscopy.SimultaneousTransfer.GeometricClass
import Langlands.AlgebraicGeometry.PointTopology.AffineBoundedTransport
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeTopologyFamily
import Langlands.GroupScheme.Rational.SplitUnipotentRationalDetection
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.GroupScheme.Reductive.RationalPointDensityProof

/-!
# Rational twisted classes are relatively open in the geometric class

This file proves `RationalClassOpenStatement`: over a nonarchimedean local field `F` of
characteristic zero, for an affine connected reductive group `G` over `F`, an automorphism `θ`
and `p ∈ G(F)`, the rational twisted class `{x⁻¹ p θ(x) : x ∈ G(F)}` is the trace of an open
subset of `G(F)` on the `F`-points of the geometric twisted class of `p`. This is a special case
of Platonov–Rapinchuk–Rapinchuk, *Algebraic Groups and Number Theory*, vol. I, 2nd ed.,
Corollary 3.9.

The proof does not construct the orbit as a scheme. Let `a : G → G` be the twisted orbit
morphism `g ↦ g⁻¹ p θ(g)` and `φ` its pullback on coordinate rings. The image of `φ` is a
finitely generated `F`-domain `B` inside the coordinate ring `A` of `G`, and by generic
smoothness in characteristic zero some localization `A_f`, `f ≠ 0`, is smooth over `B`.
Restriction of `F`-points along a smooth algebra map is open over a local field, so the `F`-points
of `D(f)` map onto a relatively open subset of the `F`-points of the zero set of `ker φ`. The
geometric class lies in that zero set, rational points are Zariski dense in `G`, and translating
by twisted conjugation gives the open set.
-/

noncomputable section

namespace Langlands.Endoscopy.SimultaneousTransfer

/-- Generic smoothness: for a finitely generated domain `A` over a field of characteristic zero
and a noetherian domain `B` embedded in `A` compatibly with the base field, some localization
`A_f` with `f ≠ 0` is smooth over `B`. -/
theorem exists_smooth_away_of_charZero {K A B : Type*} [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [IsDomain B] [Algebra K B] [Algebra B A] [IsScalarTower K B A]
    [FaithfulSMul B A] [IsNoetherianRing B] :
    ∃ f : A, f ≠ 0 ∧ Algebra.Smooth B (Localization.Away f) := by
  have : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType K B A
  have : Algebra.FinitePresentation B A := Algebra.FinitePresentation.of_finiteType.mp this
  have : IsFractionRing A (Localization.AtPrime (⊥ : Ideal A)) := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal A).primeCompl)
  let : Field (Localization.AtPrime (⊥ : Ideal A)) := IsFractionRing.toField A
  have : FaithfulSMul B (Localization.AtPrime (⊥ : Ideal A)) := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq B A (Localization.AtPrime ⊥)]
    exact (IsFractionRing.injective A _).comp (FaithfulSMul.algebraMap_injective B A)
  let := FractionRing.liftAlgebra B (Localization.AtPrime (⊥ : Ideal A))
  have : CharZero (FractionRing B) :=
    (RingHom.charZero_iff (algebraMap K (FractionRing B)).injective).mp inferInstance
  have : Algebra.EssFiniteType B (Localization.AtPrime (⊥ : Ideal A)) := inferInstance
  have : Algebra.EssFiniteType (FractionRing B) (Localization.AtPrime (⊥ : Ideal A)) :=
    Algebra.EssFiniteType.of_comp B _ _
  have : Algebra.FormallySmooth (FractionRing B) (Localization.AtPrime (⊥ : Ideal A)) :=
    inferInstance
  have : Algebra.FormallySmooth B (FractionRing B) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallySmooth B (Localization.AtPrime (⊥ : Ideal A)) :=
    Algebra.FormallySmooth.comp B (FractionRing B) _
  have : Algebra.IsSmoothAt B (⊥ : Ideal A) := this
  obtain ⟨f, hf, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth B (⊥ : Ideal A)
  exact ⟨f, by simpa using hf, hs⟩

open Langlands.AlgebraicGeometry.PointTopology

universe u

/-- Over a nonarchimedean local field of characteristic zero, for a map `φ : C → A` of finitely
generated algebras with `A` a domain, there is `f ≠ 0` in `A` such that the image of the points
with `f ≠ 0` under restriction along `φ` is relatively open in the points vanishing on `ker φ`. -/
theorem exists_isOpen_inter_eq_image (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {A C : Type u}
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
    (isOpenMap_precomp_of_smooth_localField F ψ hψ).isOpen_range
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

section Orbit

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The twisted orbit morphism `g ↦ g⁻¹ p θ(g)` through the rational point `p`. -/
def twistedOrbitMap (θ : G ≅ G) (p : rationalPoints G) : G.X ⟶ G.X :=
  (𝟙 G.X)⁻¹ * (toUnit G.X ≫ p) * θ.hom.hom.hom

/-- Composing a point `h` with the twisted orbit morphism gives `h⁻¹ p θ(h)`. -/
theorem comp_twistedOrbitMap (θ : G ≅ G) (p : rationalPoints G)
    {Y : Over (Spec (CommRingCat.of F))} (h : Y ⟶ G.X) :
    h ≫ twistedOrbitMap θ p = h⁻¹ * (toUnit Y ≫ p) * (h ≫ θ.hom.hom.hom) := by
  rw [twistedOrbitMap, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
    ← Category.assoc, toUnit_unique (h ≫ toUnit G.X) (toUnit Y)]

omit [Field F] in
private theorem eq_of_to_mk_id {S : Scheme.{u}} {T : Over S} (f g : T ⟶ Over.mk (𝟙 S)) :
    f = g := by
  ext
  simpa using (Over.w f).trans (Over.w g).symm

/-- On rational points the twisted orbit morphism is twisted conjugation of `p`. -/
theorem rational_comp_twistedOrbitMap (θ : G ≅ G) (p x : rationalPoints G) :
    x ≫ twistedOrbitMap θ p = (rationalTwist θ).conj x p := by
  rw [comp_twistedOrbitMap, show toUnit (Over.mk (𝟙 (Spec (CommRingCat.of F)))) = 𝟙 _ from
    eq_of_to_mk_id _ _, Category.id_comp]
  rfl

/-- The base-change comparison of a scalar extension of a rational point is the change of
coefficients of the point. -/
theorem baseChangeCoeffEquiv_rationalExtend_eq_changeRing (L : Type u) [Field L] [Algebra F L]
    (x : rationalPoints G) :
    GaloisPointComparison.baseChangeCoeffEquiv F L G
        (GaloisPointComparison.rationalExtend F L G x) =
      RingPoint.changeRing (Algebra.ofId F L) (rationalPointEquiv F G.X x) := by
  rw [GaloisPointComparison.baseChangeCoeffEquiv_rationalExtend,
    ← GaloisPointComparison.rationalCoeffEquiv_eq]
  rfl

/-- Changing coefficients of a rational point to `L` is composition with the structure map. -/
theorem changeRing_rationalPointEquiv_eq_toUnit_comp (L : Type u) [Field L] [Algebra F L]
    (x : rationalPoints G) :
    RingPoint.changeRing (Algebra.ofId F L) (rationalPointEquiv F G.X x) =
      toUnit (ringTest F L) ≫ x := by
  rw [show RingPoint.changeRing (Algebra.ofId F L) (rationalPointEquiv F G.X x) =
    (ringTestMap F (Algebra.ofId F L) ≫ (ringTestSelfIso F).hom) ≫ x by
      change ringTestMap F _ ≫ ((ringTestSelfIso F).hom ≫ x ≫ 𝟙 G.X) = _
      simp]
  exact congrArg (· ≫ x) (eq_of_to_mk_id _ _)

/-- The base-change comparison of a scalar extension of `x` is `x` composed with the structure
map of `Spec L`. -/
theorem baseChangeCoeffEquiv_rationalExtend_eq_toUnit_comp (L : Type u) [Field L]
    [Algebra F L] (x : rationalPoints G) :
    GaloisPointComparison.baseChangeCoeffEquiv F L G
        (GaloisPointComparison.rationalExtend F L G x) =
      toUnit ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F L))) ≫ x :=
  (baseChangeCoeffEquiv_rationalExtend_eq_changeRing L x).trans
    (changeRing_rationalPointEquiv_eq_toUnit_comp L x)

/-- A rational point of the geometric class, viewed over the algebraic closure, is the image of
an `F̄`-point under the twisted orbit morphism. -/
theorem exists_comp_twistedOrbitMap_of_mem_geometricClass (θ : G ≅ G) (p y : rationalPoints G)
    (hy : y ∈ geometricClass θ p) :
    ∃ z : RingPoint F G.X (AlgebraicClosure F),
      RingPoint.changeRing (Algebra.ofId F (AlgebraicClosure F)) (rationalPointEquiv F G.X y) =
        z ≫ twistedOrbitMap θ p := by
  obtain ⟨g, hg⟩ := hy
  let L := AlgebraicClosure F
  let c := GaloisPointComparison.baseChangeCoeffEquiv F L G
  let T := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F L))
  let z : T ⟶ G.X := c g
  have hθ : c (rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map θ.hom) g) =
      z ≫ θ.hom.hom.hom :=
    GaloisPointComparison.baseChangeCoeffEquiv_map F L θ.hom g
  have h1 : c (GaloisPointComparison.rationalExtend F L G y) =
      z⁻¹ * (toUnit T ≫ p) * (z ≫ θ.hom.hom.hom) := by
    rw [hg]
    change c ((g⁻¹ * _) * rationalPoints.map ((GroupScheme.baseChange
      (toAlgebraicClosure F)).map θ.hom) g) = _
    rw [map_mul, map_mul, map_inv, hθ, baseChangeCoeffEquiv_rationalExtend_eq_toUnit_comp]
  have h2 : z ≫ twistedOrbitMap θ p = z⁻¹ * (toUnit T ≫ p) * (z ≫ θ.hom.hom.hom) :=
    comp_twistedOrbitMap θ p z
  exact ⟨z, (baseChangeCoeffEquiv_rationalExtend_eq_changeRing L y).symm.trans
    (h1.trans h2.symm)⟩

/-- Every coordinate function killed by the pullback of the twisted orbit morphism vanishes at
each rational point of the geometric class. -/
theorem eval_eq_zero_of_mem_geometricClass [IsAffine G.X.left] (θ : G ≅ G)
    (p y : rationalPoints G) (hy : y ∈ geometricClass θ p) (u : AffineCoordinateRing F G.X)
    (hu : affineCoordinatePullback F (twistedOrbitMap θ p) u = 0) :
    affineSchemePointEquiv F G.X F (rationalPointEquiv F G.X y) u = 0 := by
  obtain ⟨z, hz⟩ := exists_comp_twistedOrbitMap_of_mem_geometricClass θ p y hy
  have h := congrArg (fun q => affineSchemePointEquiv F G.X (AlgebraicClosure F) q u) hz
  simp only [affineSchemePointEquiv_changeRing, affineSchemePointEquiv_natural,
    AlgPoint.mapCoefficients_apply, AlgPoint.precomp_apply, hu] at h
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_zero]
  exact h.trans (map_zero _)

/-- Extending scalars of rational points commutes with an automorphism and its base change. -/
theorem rationalExtend_map (L : Type u) [Field L] [Algebra F L] (θ : G ≅ G)
    (x : rationalPoints G) :
    GaloisPointComparison.rationalExtend F L G (rationalPoints.map θ.hom x) =
      rationalPoints.map ((GroupScheme.baseChange (GaloisPointComparison.baseMap F L)).map θ.hom)
        (GaloisPointComparison.rationalExtend F L G x) := by
  apply (GaloisPointComparison.baseChangeCoeffEquiv F L G).injective
  rw [GaloisPointComparison.baseChangeCoeffEquiv_map,
    baseChangeCoeffEquiv_rationalExtend_eq_toUnit_comp,
    baseChangeCoeffEquiv_rationalExtend_eq_toUnit_comp, affinePointsTarget_apply,
    rationalPoints.map_apply, Category.assoc]

/-- A rational point lies in its own geometric twisted class. -/
theorem self_mem_geometricClass (θ : G ≅ G) (p : rationalPoints G) :
    p ∈ geometricClass θ p := by
  refine ⟨1, ?_⟩
  change _ = 1⁻¹ * _ * rationalPoints.mapEquiv _ 1
  rw [map_one, inv_one, one_mul, mul_one]

/-- The geometric twisted class is stable under rational twisted conjugation. -/
theorem conj_mem_geometricClass (θ : G ≅ G) (p x y : rationalPoints G)
    (hy : y ∈ geometricClass θ p) : (rationalTwist θ).conj x y ∈ geometricClass θ p := by
  obtain ⟨g, hg⟩ := hy
  let e := GaloisPointComparison.rationalExtend F (AlgebraicClosure F) G
  refine ⟨g * e x, ?_⟩
  rw [TwistedSpace.conj_mul, ← hg]
  change e (x⁻¹ * y * rationalPoints.map θ.hom x) =
    (e x)⁻¹ * e y * rationalPoints.map _ (e x)
  rw [map_mul, map_mul, map_inv, rationalExtend_map]
  rfl

end Orbit

section Density

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A nonzero coordinate function of a connected reductive group over an infinite field is
nonzero at some rational point. -/
theorem exists_eval_ne_zero [Infinite F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (f : AffineCoordinateRing F G.X) (hf : f ≠ 0) :
    ∃ x : rationalPoints G, affineSchemePointEquiv F G.X F (rationalPointEquiv F G.X x) f ≠ 0 := by
  by_contra h
  push Not at h
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsIntegral G.X.left := CharacterLatticeProof.isIntegral_of_smooth F G.X.hom
  apply hf
  apply RationalDensity.rationalPointsDetectFunctions_of_dense (X := G.X)
    (reductiveRationalPointDensity F G hG)
  intro x
  have h1 := rationalPointAlgebraHom_apply_appTop F x f
  have h2 : rationalPointAlgebraHom F G.X x f = 0 := h x
  rw [h2] at h1
  apply (Scheme.ΓSpecIso (CommRingCat.of F)).commRingCatIsoToRingEquiv.injective
  exact h1.symm.trans (map_zero _).symm

end Density

/-- Twisted conjugation by the identity is the identity. -/
theorem twistedSpace_conj_one {P X : Type*} [Group P] (B : TwistedSpace P X) (q : X) :
    B.conj 1 q = q := by
  rw [TwistedSpace.conj, inv_one, B.one_left, B.right_one]

/-- Translating a set `W` around by twisted conjugation cuts out the orbit of `p` from an
invariant set `Y` containing `p`, provided `W ∩ Y` lies in the orbit and meets it. -/
theorem iUnion_preimage_inter_eq_range {P X : Type*} [Group P] (B : TwistedSpace P X) (p : X)
    (Y W : Set X) (hY : ∀ x y, y ∈ Y → B.conj x y ∈ Y) (hp : p ∈ Y)
    (hWY : ∀ y ∈ W, y ∈ Y → ∃ x, B.conj x p = y) (x₀ : P) (hx₀ : B.conj x₀ p ∈ W) :
    (⋃ x, B.conj x ⁻¹' W) ∩ Y = Set.range fun x => B.conj x p := by
  ext y
  constructor
  · rintro ⟨hyU, hyY⟩
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hyU
    obtain ⟨x₂, hx₂⟩ := hWY _ hx (hY x y hyY)
    refine ⟨x₂ * x⁻¹, ?_⟩
    change B.conj (x₂ * x⁻¹) p = y
    rw [B.conj_mul, hx₂, ← B.conj_mul, mul_inv_cancel, twistedSpace_conj_one]
  · rintro ⟨x₁, rfl⟩
    refine ⟨Set.mem_iUnion.mpr ⟨x₁⁻¹ * x₀, ?_⟩, hY x₁ p hp⟩
    change B.conj (x₁⁻¹ * x₀) (B.conj x₁ p) ∈ W
    rw [← B.conj_mul, mul_inv_cancel_left]
    exact hx₀

section Assembly

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped _root_.CategoryTheory.MonObj

variable {F : Type u} [Field F] [TopologicalSpace F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]

/-- In coordinates, twisted conjugation of `p` is restriction along the pullback of the twisted
orbit morphism. -/
theorem affineRationalPointHomeomorph_conj (θ : G ≅ G) (p x : rationalPoints G) :
    affineRationalPointHomeomorph F G.X ((rationalTwist θ).conj x p) =
      AlgPoint.precomp (affineCoordinatePullback F (twistedOrbitMap θ p))
        (affineRationalPointHomeomorph F G.X x) := by
  rw [← rational_comp_twistedOrbitMap, affineRationalPointHomeomorph_apply,
    affineRationalPointHomeomorph_apply]
  exact affineRationalPoint_natural F _ x

/-- A rational point of the geometric class whose coordinates lie in `V` is a rational twisted
conjugate of `p`, when `V` meets the zero set of the kernel exactly in the image of `D`. -/
theorem exists_conj_eq_of_mem (θ : G ≅ G) (p : rationalPoints G)
    (V : Set (AlgPoint F (AffineCoordinateRing F G.X) F))
    (D : Set (AlgPoint F (AffineCoordinateRing F G.X) F))
    (hVeq : V ∩ {z | ∀ u, affineCoordinatePullback F (twistedOrbitMap θ p) u = 0 → z u = 0} =
      AlgPoint.precomp (affineCoordinatePullback F (twistedOrbitMap θ p)) '' D)
    (y : rationalPoints G) (hyV : affineRationalPointHomeomorph F G.X y ∈ V)
    (hyY : y ∈ geometricClass θ p) :
    ∃ x, (rationalTwist θ).conj x p = y := by
  let : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X
  have hmem : affineRationalPointHomeomorph F G.X y ∈
      V ∩ {z | ∀ u, affineCoordinatePullback F (twistedOrbitMap θ p) u = 0 → z u = 0} := by
    refine ⟨hyV, fun u hu => ?_⟩
    rw [affineRationalPointHomeomorph_apply]
    exact eval_eq_zero_of_mem_geometricClass θ p y hyY u hu
  rw [hVeq] at hmem
  obtain ⟨w, -, hw⟩ := hmem
  refine ⟨(affineRationalPointHomeomorph F G.X).symm w, ?_⟩
  apply (affineRationalPointHomeomorph F G.X).injective
  rw [affineRationalPointHomeomorph_conj, Homeomorph.apply_symm_apply, hw]

open scoped PointInstances

/-- The union of the twisted-conjugation translates of an open set of rational points is open. -/
theorem isOpen_iUnion_conj_preimage [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [LocallyOfFiniteType G.X.hom] (θ : G ≅ G) (W : Set (rationalPoints G)) (hW : IsOpen W) :
    IsOpen (⋃ x : rationalPoints G, (rationalTwist θ).conj x ⁻¹' W) := by
  refine isOpen_iUnion fun x => ?_
  have hc : Continuous ((rationalTwist θ).conj x) := by
    change Continuous fun y : rationalPoints G => x⁻¹ * y * rationalPoints.mapEquiv θ x
    exact (continuous_const.mul continuous_id).mul continuous_const
  exact hW.preimage hc

end Assembly

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme in
open scoped _root_.CategoryTheory.MonObj PointInstances in
/-- Rational twisted classes are relatively open in the rational points of the geometric
class. -/
theorem rationalClassOpen : RationalClassOpenStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ hG θ p
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsIntegral G.X.left := CharacterLatticeProof.isIntegral_of_smooth F G.X.hom
  let : IsDomain (AffineCoordinateRing F G.X) := inferInstanceAs (IsDomain Γ(G.X.left, ⊤))
  have : Algebra.FiniteType F (AffineCoordinateRing F G.X) :=
    (affineCoordinate_finiteType_iff F G.X).mpr inferInstance
  obtain ⟨f, hf0, V, hV, hVeq⟩ :=
    exists_isOpen_inter_eq_image F (affineCoordinatePullback F (twistedOrbitMap θ p))
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero hG f hf0
  let e := affineRationalPointHomeomorph F G.X
  refine ⟨⋃ x, (rationalTwist θ).conj x ⁻¹' (e ⁻¹' V),
    isOpen_iUnion_conj_preimage θ _ (hV.preimage e.continuous), ?_⟩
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

end Langlands.Endoscopy.SimultaneousTransfer
