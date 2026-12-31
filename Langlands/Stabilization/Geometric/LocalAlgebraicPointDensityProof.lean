import Langlands.Stabilization.Geometric.LocalAlgebraicPointDensityStatement
import Langlands.Global.AdelicSmoothLocalOpen
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeTopologyFamily
import Langlands.AlgebraicGeometry.PointTopology.AffineWeilRestrictionMaps
import Langlands.AlgebraicGeometry.PointTopology.AdicSmoothPointLifting
import Langlands.AlgebraicGeometry.PointTopology.CompleteFieldWeilRestrictionTopology
import Langlands.AlgebraicGeometry.PointTopology.AffineProofs
import Langlands.AlgebraicGeometry.PointTopology.Localization
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Adjoin.Field

/-! # Local approximation by algebraic points using étale coordinates -/

open CategoryTheory AlgebraicGeometry Langlands.Global
open Langlands.AlgebraicGeometry.PointTopology
open scoped TensorProduct

noncomputable section

namespace Langlands.Stabilization.Geometric

set_option backward.isDefEq.respectTransparency false

section AlgebraPoints

variable (F K : Type) [Field F] [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
variable (A B : Type) [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
  [Algebra A B] [IsScalarTower F A B]

/-- Openness for the restriction of algebra maps with values in a complete field. -/
private theorem isOpenMap_smoothRestriction [Algebra.Smooth A B] :
    IsOpenMap (AlgPoint.precomp (S := K) (IsScalarTower.toAlgHom F A B)) := by
  let φ := IsScalarTower.toAlgHom F A B
  let f := ringTestMap F φ
  have : Smooth f.left := by
    change Smooth (Spec.algebraMap A B)
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr inferInstance)
  have hop := isOpenMap_completeFieldCoefficientSmoothPointMap F K f
  rw [schemePointTopology_eq_affine, schemePointTopology_eq_affine] at hop
  let eA := spectrumAlgebraPointHomeomorph F K A
  let eB := spectrumAlgebraPointHomeomorph F K B
  have he : AlgPoint.precomp (S := K) φ =
      eA ∘ (fun p => p ≫ f) ∘ eB.symm := by
    funext q
    obtain ⟨p, rfl⟩ := eB.surjective q
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact (affineRingPointEquiv_postcomp_ringTestMap F φ p).symm
  rw [show IsScalarTower.toAlgHom F A B = φ from rfl, he]
  exact eA.isOpenMap.comp (hop.comp eB.symm.isOpenMap)

omit [CompleteSpace K] [IsScalarTower F A B] in
/-- After specializing the base to an `F`-point, the fibre of a quasi-finite
algebra is finite over `F`. Its elements remain integral under evaluation. -/
private theorem isIntegral_of_rationalRestriction [Algebra.QuasiFinite A B]
    (p : A →ₐ[F] F) (q : B →ₐ[F] K)
    (h : ∀ a, q (algebraMap A B a) = algebraMap F K (p a)) (b : B) :
    IsIntegral F (q b) := by
  let : Algebra A F := p.toRingHom.toAlgebra
  let : Algebra A K := ((algebraMap F K).comp p.toRingHom).toAlgebra
  let : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let q' : B →ₐ[A] K := { __ := q.toRingHom, commutes' := h }
  let : Module.Finite F (F ⊗[A] B) := .of_quasiFinite
  have hb := (Algebra.IsIntegral.isIntegral (R := F) ((1 : F) ⊗ₜ[A] b)).map
    (AlgHom.liftEquiv A F B K q')
  rw [AlgHom.liftEquiv_tmul, one_smul] at hb
  exact hb

/-- On an étale chart we can impose rational values on the coordinates. -/
private theorem exists_integral_etalePoint (hd : DenseRange (algebraMap F K))
    (n : ℕ) [Algebra (MvPolynomial (Fin n) F) B]
    [IsScalarTower F (MvPolynomial (Fin n) F) B]
    [Algebra.Etale (MvPolynomial (Fin n) F) B]
    (U : Set (AlgPoint F B K)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, ∀ b, IsIntegral F (q b) := by
  let φ := IsScalarTower.toAlgHom F (MvPolynomial (Fin n) F) B
  let e := AlgPoint.polynomialPointHomeomorph (R := F) (S := K) (Fin n)
  let r := e ∘ AlgPoint.precomp (S := K) φ
  have hop : IsOpenMap r := e.isOpenMap.comp
    (isOpenMap_smoothRestriction F K (MvPolynomial (Fin n) F) B)
  have hd' : DenseRange (Pi.map fun _ : Fin n => algebraMap F K) :=
    DenseRange.piMap fun _ => hd
  obtain ⟨t, q, hq, heq⟩ := hd'.exists_mem_open (hop U hU) (hne.image r)
  refine ⟨q, hq, isIntegral_of_rationalRestriction F K (MvPolynomial (Fin n) F) B
    (MvPolynomial.aeval t) q.toAlgHom ?_⟩
  have hp : q.toAlgHom.comp φ = (Algebra.ofId F K).comp (MvPolynomial.aeval t) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact congrFun heq i
  exact fun a => DFunLike.congr_fun hp a

/-- A smooth algebra admits a standard étale chart around the kernel of any
chosen point. Pull the open set back to this chart and then restrict a lift. -/
private theorem exists_integral_smoothPoint (hd : DenseRange (algebraMap F K))
    [Algebra.Smooth F B] (U : Set (AlgPoint F B K)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, ∀ b, IsIntegral F (q b) := by
  obtain ⟨q, hq⟩ := hne
  let p := RingHom.ker q.toAlgHom.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime q.toAlgHom.toRingHom
  obtain ⟨f, hfp, n, polyAlgebra, polyTower, hEtale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := p)
  let := polyAlgebra
  let := polyTower
  let := hEtale
  let g := AlgPoint.precomp (S := K) (Algebra.algHom F B (Localization.Away f))
  have hqg : q ∈ Set.range g := by
    unfold g
    rw [AlgPoint.range_precomp_localization (Submonoid.powers f)]
    exact (AlgPoint.unit_powers_iff f q).mpr (isUnit_iff_ne_zero.mpr hfp)
  obtain ⟨q', rfl⟩ := hqg
  obtain ⟨z, hz, hint⟩ := exists_integral_etalePoint F K (Localization.Away f) hd n
    (g ⁻¹' U) (hU.preimage (AlgPoint.continuous_precomp _)) ⟨q', hq⟩
  exact ⟨g z, hz, fun b => hint (algebraMap B (Localization.Away f) b)⟩

end AlgebraPoints

section Comparison

variable (F K : Type) [Field F] [Field K] [Algebra F K]

/-- The specified map of spectra comes from an `F`-algebra embedding. -/
private theorem exists_closureEmbedding (c : ClosureMap F K) :
    ∃ i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K,
      Spec.map (CommRingCat.ofHom i.toRingHom) = c.embed.left := by
  have h : c.embed.left ≫ Spec.algebraMap F (AlgebraicClosure F) =
      Spec.algebraMap F (AlgebraicClosure K) := by
    refine (Over.w c.embed).trans ?_
    change Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F K)) =
      Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure K)))
    rw [← Spec.map_comp, IsScalarTower.algebraMap_eq F K (AlgebraicClosure K)]
    rfl
  refine ⟨Spec.homEquivAlgHom ⟨c.embed.left, h⟩, ?_⟩
  exact Spec.map_preimage c.embed.left

/-- Algebraic values in the comparison field lie in the image of *any*
embedding of the algebraic closure over the base. -/
private theorem lift_integralPoint (c : ClosureMap F K)
    (X : Over (Spec (CommRingCat.of F))) [IsAffine X.left] (x : RingPoint F X K)
    (hx : ∀ a, IsIntegral F (affineSchemePointEquiv F X K x a)) :
    ∃ y : barSpec F ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ x.left =
        c.embed.left ≫ y.left := by
  obtain ⟨i, hi⟩ := exists_closureEmbedding F K c
  let j := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  let r := j.comp (affineSchemePointEquiv F X K x).toAlgHom
  have hr : ∀ a, r a ∈ i.range := fun a =>
    ((hx a).map j).mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) i
  let e := AlgEquiv.ofInjectiveField i
  let s := e.symm.toAlgHom.comp (r.codRestrict i.range hr)
  let y := (affineSchemePointEquiv F X (AlgebraicClosure F)).symm (AlgPoint.ofAlgHom s)
  have heq : RingPoint.changeRing j x = RingPoint.changeRing i y := by
    apply (affineSchemePointEquiv F X (AlgebraicClosure K)).injective
    rw [affineSchemePointEquiv_changeRing, affineSchemePointEquiv_changeRing]
    unfold y
    rw [Equiv.apply_symm_apply]
    apply AlgPoint.ext
    intro a
    exact congrArg Subtype.val (e.apply_symm_apply (r.codRestrict i.range hr a)).symm
  refine ⟨y, ?_⟩
  rw [← hi]
  exact congrArg Over.Hom.left heq

end Comparison

/-- Approximation over a dense subfield of a complete nontrivially normed field. -/
private theorem exists_algebraicPoint (F K : Type) [Field F] [NontriviallyNormedField K]
    [CompleteSpace K] [Algebra F K] (hd : DenseRange (algebraMap F K))
    (c : ClosureMap F K) (X : Over (Spec (CommRingCat.of F))) [IsAffine X.left]
    [Smooth X.hom] (W : Set (RingPoint F X K)) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ x ∈ W, ∃ y : barSpec F ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ x.left =
        c.embed.left ≫ y.left := by
  let := smooth_affineCoordinateRing F X
  let e := affineSchemePointHomeomorph F X K
  obtain ⟨_, ⟨x, hx, rfl⟩, hint⟩ := exists_integral_smoothPoint F K (AffineCoordinateRing F X)
    hd (e '' W) (e.isOpenMap W hW) (hne.image e)
  exact ⟨x, hx, lift_integralPoint F K c X x hint⟩

/-- Algebraic points are dense at each infinite and finite place. -/
theorem localAlgebraicPointDensity : LocalAlgebraicPointDensityStatement := by
  intro F _ _ v
  cases v with
  | inl w =>
    let : NontriviallyNormedField w.Completion := infiniteCompletionNontriviallyNormedField w
    apply exists_algebraicPoint F w.Completion
    apply (NumberField.InfinitePlace.Completion.denseRange_coe w).mono
    rintro _ ⟨a, rfl⟩
    exact ⟨WithAbs.equiv w.1 a, rfl⟩
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact exists_algebraicPoint F (FiniteCompletion F v) (v.denseRange_algebraMap F)

end Langlands.Stabilization.Geometric
