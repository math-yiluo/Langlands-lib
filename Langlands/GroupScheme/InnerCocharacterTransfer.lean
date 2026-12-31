import Langlands.GroupScheme.InnerCocharacterTransferStatement
import Langlands.GroupScheme.CentralIsogeny.FiniteGaloisCoefficientLift
import Langlands.GroupScheme.Rational.QuasiSplitIsotropicTwistSplitLineReduction
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.LocalGroupIsoRefinement

/-! # Dominant transfer of a cocharacter for an adjoint-valued inner twist -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
namespace InnerTransfer

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Lift
open Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints
open IsCentralIsogeny

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  {G H : GroupScheme (Spec (CommRingCat.of k))} {f : G ⟶ H}

/-- The residue-field argument of `IsCentralIsogeny.exists_finiteGalois_coefficient_lifts`
only uses local finite type and surjectivity. This permits an adjoint quotient
with a positive-dimensional kernel. -/
private theorem liftValues (hf : IsAdjointQuotient f) [CharZero k] {I : Type v} [Finite I]
    (a : I → H.affinePoints (CommAlgCat.of k L)) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : FiniteDimensional k E) (_ : IsGalois k E)
      (_ : Algebra L E) (_ : IsScalarTower k L E),
      ∀ i, ∃ b : G.affinePoints (CommAlgCat.of k E),
        G.affinePointsTarget f (CommAlgCat.of k E) b =
          GaloisPoint.relativeExtend k L E H (a i) := by
  classical
  let X (i : I) := coefficientLiftFiber f (a i)
  let π (i : I) : X i ⟶ Spec (CommRingCat.of L) := pullback.fst (a i).left f.hom.hom.left
  let : LocallyOfFinitePresentation f.hom.hom.left := hf.locallyOfFinitePresentation
  let : Surjective f.hom.hom.left := hf.surjective
  let hft (i : I) : LocallyOfFiniteType (π i) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst (a i).left f.hom.hom.left))
  have hpoint (i : I) : ∃ x : X i, IsClosed ({x} : Set (X i)) := by
    let : Surjective (π i) :=
      inferInstanceAs (Surjective (pullback.fst (a i).left f.hom.hom.left))
    obtain ⟨x, _⟩ := (π i).surjective (IsLocalRing.closedPoint L)
    obtain ⟨z, hz, _⟩ := exists_closed_specialization (π i) x
    exact ⟨z, hz⟩
  choose x hx using hpoint
  let R (i : I) := (X i).residueField (x i)
  let hR (i : I) : Algebra L (R i) := residueFieldAlgebra (π i) (x i)
  let hdim (i : I) : FiniteDimensional L (R i) :=
    residueField_finiteDimensional (π i) (x i) (hx i)
  let ψ (i : I) : R i →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  let M : IntermediateField L (AlgebraicClosure L) := ⨆ i, (ψ i).fieldRange
  let hdimRange (i : I) : FiniteDimensional L (ψ i).fieldRange :=
    (ψ i).toLinearMap.finiteDimensional_range
  let : FiniteDimensional L M :=
    IntermediateField.finiteDimensional_iSup_of_finite (t := fun i => (ψ i).fieldRange)
  let : FiniteDimensional k M := FiniteDimensional.trans k L M
  obtain ⟨E, hEfin, hEgal, ⟨φ⟩⟩ := exists_finite_galois_algHom k M
  let j := φ.comp (IsScalarTower.toAlgHom k L M)
  let : Algebra L E := j.toRingHom.toAlgebra
  let : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
  refine ⟨E, inferInstance, inferInstance, hEfin, hEgal, inferInstance, inferInstance, fun i => ?_⟩
  let ρ : R i →ₐ[L] M := (ψ i).codRestrict M.toSubalgebra
    (fun t => (le_iSup (fun i => (ψ i).fieldRange) i) ⟨t, rfl⟩)
  let θ : R i →+* E := φ.toRingHom.comp ρ.toRingHom
  have hθ : θ.comp (algebraMap L (R i)) = j.toRingHom := by
    apply RingHom.ext
    intro t
    change φ (ρ (algebraMap L (R i) t)) = φ (algebraMap L M t)
    rw [ρ.commutes]
  let r := (X i).fromSpecResidueField (x i)
  have hr : r ≫ π i = Spec.map (CommRingCat.ofHom (algebraMap L (R i))) := by
    change r ≫ π i = Spec.map (Spec.preimage (r ≫ π i))
    exact (Spec.map_preimage _).symm
  let y := Spec.map (CommRingCat.ofHom θ) ≫ r ≫ pullback.snd (a i).left f.hom.hom.left
  have hy : y ≫ f.hom.hom.left = Spec.map (CommRingCat.ofHom j.toRingHom) ≫ (a i).left := by
    simp only [y, Category.assoc]
    rw [← pullback.condition, ← Category.assoc r, hr, ← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun g : L →+* E => Spec.map (CommRingCat.ofHom g) ≫ (a i).left) hθ
  let b : G.affinePoints (CommAlgCat.of k E) := Over.homMk y (by
    change y ≫ G.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k E))
    rw [← Over.w f.hom.hom, ← Category.assoc, hy, Category.assoc, Over.w (a i)]
    change Spec.map (CommRingCat.ofHom j.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k L)) = _
    rw [← Spec.map_comp]
    congr 1
    exact congrArg CommRingCat.ofHom (RingHom.ext fun t => j.commutes t))
  exact ⟨b, Over.OverMorphism.ext hy⟩

end Lift

open GaloisCocycle

variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}

/-- Pass to a single cover on which each Galois discrepancy is given by a group
point. The points are not required to form a cocycle. -/
private theorem liftedIso [CharZero K] (q : QuasiSplitInnerForm G) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (φ : LocalGroupIso q.model G (cover K L)),
      ∀ σ : L ≃ₐ[K] L, ∃ g : cover K L ⟶ q.model.X,
        ∀ {Z : Over (Spec (CommRingCat.of K))} (a : Z ⟶ cover K L) (x : Z ⟶ q.model.X),
          φ.toFun a ((a ≫ g) * x * (a ≫ g)⁻¹) = φ.toFun (a ≫ arrow K L σ) x := by
  obtain ⟨L, _, _, fin, gal, _, _, h⟩ := liftValues q.isAdjointQuotient (value q.cocycle)
  let r := coverMap K q.carrier L
  let φ := q.localIso.refine r
  let ξ := q.cocycle.refine r
  refine ⟨L, inferInstance, inferInstance, fin, gal, φ, fun σ => ?_⟩
  obtain ⟨g, hg⟩ := h (σ.restrictNormal q.carrier)
  have hval : g ≫ q.quotient.hom.hom = value ξ σ := by
    rw [show ξ = q.cocycle.refine (coverMap K q.carrier L) from rfl, value_refine]
    exact hg
  refine ⟨g, fun {Z} a x => ?_⟩
  have ha : ξ.toFun a (a ≫ arrow K L σ) = (a ≫ g) ≫ q.quotient.hom.hom := by
    rw [Category.assoc, hval]
    simpa only [Category.comp_id, value] using ξ.naturality a (𝟙 _) (arrow K L σ)
  have hφ : φ.HasDiscrepancy q.isAdjointQuotient.innerAction ξ :=
    LocalGroupIso.HasDiscrepancy.refine q.hasDiscrepancy r
  rw [← q.isAdjointQuotient.innerAction_act_lift, ← ha, hφ]

-- Adapt the transport computation of `QuasiSplitIsotropicTwistSplitLineReduction`
-- to an individual lift of the discrepancy for one automorphism.
section Transport

variable {S U : Scheme.{u}} (b : U ⟶ S) {G H : GroupScheme S}

private theorem transportPoints (φ : LocalGroupIso G H (Over.mk b))
    (m : (Gm S).toGrp ⟶ H) (T : Over U) (t : T ⟶ (Gm U).X) :
    baseChangePointsEquiv b G T
      (t ≫ ((Gm.baseChangeIso b).inv ≫ φ.transportedCocharacter m).hom.hom) =
    (φ.toFun (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T)).symm
      ((Gm.pointsEquiv S ((Over.map b).obj T)).symm (Gm.pointsEquiv U T t) ≫ m.hom.hom) := by
  rw [LocalGroupIso.transportedCocharacter, LocalGroupIso.comp_comp_hom,
    LocalGroupIso.comp_comp_hom]
  erw [φ.toBaseChangeIso_inv_points]
  rw [baseChangePointsEquiv_comp]
  have ht : baseChangePointsEquiv b (Gm S).toGrp T
      (t ≫ (Gm.baseChangeIso b).inv.hom.hom) =
      (Gm.pointsEquiv S ((Over.map b).obj T)).symm (Gm.pointsEquiv U T t) := by
    apply (Gm.pointsEquiv S ((Over.map b).obj T)).injective
    rw [MulEquiv.apply_symm_apply]
    exact Gm.baseChangeUnitsEquiv_baseChangeIso_inv b T t
  erw [ht]

private theorem transportConjugate (φ : LocalGroupIso G H (Over.mk b))
    (m : (Gm S).toGrp ⟶ H) (a : U ⟶ U) (ha : a ≫ b = b) (g : Over.mk b ⟶ G.X)
    (hg : ∀ {Z : Over S} (c : Z ⟶ Over.mk b) (x : Z ⟶ G.X),
      φ.toFun c ((c ≫ g) * x * (c ≫ g)⁻¹) = φ.toFun (c ≫ LocalGroupIso.coverMap b a ha) x) :
    let χ := (Gm.baseChangeIso b).inv ≫ φ.transportedCocharacter m
    HomConjugate (transportCocharacter b a ha G χ) χ := by
  dsimp only
  apply (homConjugate_iff_points _ _).mpr
  let q := LocalGroupIso.coverMap b a ha
  refine ⟨(baseChangeBasePointsEquiv b G).symm g, fun T t => ?_⟩
  apply (baseChangePointsEquiv b G T).injective
  let r := (descentTestIso b a ha T).hom
  let T' := (Over.map a).obj T
  let c : (Over.map b).obj T ⟶ Over.mk b :=
    LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T
  let c' : (Over.map b).obj T' ⟶ Over.mk b :=
    LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T'
  have hpoint : baseChangePointsEquiv b G T
      (((GroupScheme.baseChange b).obj G).constantPoint
        ((baseChangeBasePointsEquiv b G).symm g) T) =
      c ≫ g := by
    calc
      _ = c ≫ (baseChangeBasePointsEquiv b G)
          ((baseChangeBasePointsEquiv b G).symm g) :=
        LocalGroupIso.baseChangePointsEquiv_constantSection (U := Over.mk b) _ T
      _ = _ := by rw [MulEquiv.apply_symm_apply]
  rw [map_mul, map_mul, map_inv, hpoint, transportCocharacter_points,
    transportPoints, transportPoints, MulEquiv.apply_symm_apply]
  let t₀ := (Gm.pointsEquiv S ((Over.map b).obj T)).symm (Gm.pointsEquiv U T t)
  let t₁ := (Gm.pointsEquiv S ((Over.map b).obj T')).symm (Gm.pointsEquiv U T t)
  have hunit : r ≫ t₁ = t₀ := by
    apply (Gm.pointsEquiv S ((Over.map b).obj T)).injective
    rw [Gm.pointsEquiv_naturality]
    dsimp only [t₁, t₀]
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    change Units.map (𝟙 T.left : T.left ⟶ T.left).appTop.hom.toMonoidHom _ = _
    simp
  have hval : r ≫ (φ.toFun c').symm (t₁ ≫ m.hom.hom) =
      (φ.toFun (c ≫ q)).symm (t₀ ≫ m.hom.hom) := by
    calc
      _ = (φ.toFun (r ≫ c')).symm (r ≫ (t₁ ≫ m.hom.hom)) :=
        (φ.symm.naturality r c' (t₁ ≫ m.hom.hom)).symm
      _ = _ := by
        rw [show r ≫ c' = c ≫ q from LocalGroupIso.testPoint_descent b a ha T,
          ← Category.assoc, hunit]
  change (c ≫ g) * (r ≫ (φ.toFun c').symm (t₁ ≫ m.hom.hom)) * (c ≫ g)⁻¹ =
    (φ.toFun c).symm (t₀ ≫ m.hom.hom)
  rw [hval]
  apply (φ.toFun c).injective
  rw [hg, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end Transport

variable {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Choose the dominant conjugate and descend it by uniqueness in the fixed Borel pair. -/
private theorem dominantTransfer {B : GroupScheme (Spec (CommRingCat.of K))}
    (hqs : IsQuasiSplit G) (j : B ⟶ G) (hj : IsGeometricBorelSubgroup j)
    (φ : LocalGroupIso G H (cover K L))
    (hφ : ∀ σ : L ≃ₐ[K] L, ∃ g : cover K L ⟶ G.X,
      ∀ {Z : Over (Spec (CommRingCat.of K))} (a : Z ⟶ cover K L) (x : Z ⟶ G.X),
        φ.toFun a ((a ≫ g) * x * (a ≫ g)⁻¹) = φ.toFun (a ≫ arrow K L σ) x)
    (m : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H) :
    let b := algebraBaseMap K L
    let Gₗ := (GroupScheme.baseChange b).obj G
    ∃ (ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G) (p : Over.mk (𝟙 _) ⟶ Gₗ.X),
      SubgroupFunctor.range j ≤ Dynamic.parabolic ν ∧
      (GroupScheme.baseChange b).map ν ≫ (Gₗ.innerIso p).hom = φ.transportedCocharacter m := by
  dsimp only
  let b := algebraBaseMap K L
  let bc := GroupScheme.baseChange b
  let Gₗ := bc.obj G
  let χ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶ Gₗ :=
    (Gm.baseChangeIso b).inv ≫ φ.transportedCocharacter m
  have hG := hqs.isConnectedReductive
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨T, f, hi⟩ :=
    StarActionQuasiSplit.exists_isMaximalTorus_comp_of_isGeometricBorel hG hj
  let i := f ≫ j
  let Tₗ := (CommGroupScheme.baseChange b).obj T
  let iₗ : Tₗ.toGrp ⟶ Gₗ := bc.map i
  let jₗ := bc.map j
  have hGₗ : IsConnectedReductive Gₗ := connectedReductiveFieldExtensionStatement K L G hG
  have hjₗ : IsGeometricBorelSubgroup jₗ := hj.baseChange hG b
  have hiₗ : IsMaximalTorus iₗ := maximalTorusBaseChangeForward K L G T i hi
  have hfₗ : bc.map f ≫ jₗ = iₗ := (bc.map_comp f j).symm
  obtain ⟨dominant, unique⟩ := borelCocharacterConjugacy L hGₗ hjₗ hiₗ (bc.map f) hfₗ
  obtain ⟨g, ζ, hg, hζ⟩ := dominant χ
  let ψ := CommGroupScheme.groupHom ζ ≫ iₗ
  have hconj : HomConjugate χ ψ := ⟨g, hg⟩
  have hfixed : GaloisCocharacterDescent.IsInvariant K L G ψ := by
    intro σ
    let a := galoisBaseMap K L σ
    let ha : a ≫ b = b := galoisBaseMap_over K L σ
    let ζσ := cocharacterLattice.transport b a ha T ζ
    have htransport : CommGroupScheme.groupHom ζσ ≫ iₗ =
        transportCocharacter b a ha G ψ :=
      cocharacterLattice.groupHom_transport_comp b a ha T i ζ
    have hdom : SubgroupFunctor.range jₗ ≤ Dynamic.parabolic (CommGroupScheme.groupHom ζσ ≫ iₗ) := by
      rw [htransport, Dynamic.parabolic_transportCocharacter_eq_descentTransport]
      have hle := SubgroupFunctor.comap_mono (f := (descentBaseChangeIso b a ha G).inv)
        (SubgroupFunctor.baseChange_mono a hζ)
      change SubgroupFunctor.descentTransport b a ha G (SubgroupFunctor.range jₗ) ≤
        SubgroupFunctor.descentTransport b a ha G (Dynamic.parabolic ψ) at hle
      rw [← show (SubgroupFunctor.range j).baseChange b = SubgroupFunctor.range jₗ from
        SubgroupFunctor.range_baseChange b j, SubgroupFunctor.descentTransport_baseChange,
        SubgroupFunctor.range_baseChange] at hle
      exact hle
    obtain ⟨u, hu⟩ := hφ σ
    have hover : HomConjugate (transportCocharacter b a ha G χ) χ :=
      transportConjugate b φ m a ha u hu
    obtain ⟨p, hp⟩ :=
      ((hconj.transportCocharacter b a ha G).symm.trans hover).trans hconj
    have hp' : (CommGroupScheme.groupHom ζσ ≫ iₗ) ≫ (Gₗ.innerIso p).hom = ψ := by
      rw [htransport]
      exact hp
    have hζeq : ζσ = ζ := unique ζσ ζ p hdom hζ hp'
    exact htransport.symm.trans (congrArg (fun z => CommGroupScheme.groupHom z ≫ iₗ) hζeq)
  let ν := GaloisCocharacterDescent.descend K L G ψ hfixed
  obtain ⟨p, hp⟩ := hconj.symm
  have hp' : bc.map ν ≫ (Gₗ.innerIso p).hom = φ.transportedCocharacter m := by
    apply (cancel_epi (Gm.baseChangeIso b).inv).mp
    rw [← Category.assoc]
    exact (congrArg (fun z => z ≫ (Gₗ.innerIso p).hom)
      (GaloisCocharacterDescent.baseChange_descend K L G ψ hfixed)).trans hp
  refine ⟨ν, p, ?_, hp'⟩
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Flat b := (fieldExtension_fpqc K L).2.1
  let : Surjective b := (fieldExtension_fpqc K L).1
  let : QuasiCompact b := (fieldExtension_fpqc K L).2.2
  have hP := Dynamic.Affine.isRepresentedBy_parabolicHom ν
  let := hP.1
  rw [← hP.2]
  apply SubgroupFunctor.le_range_of_baseChange_le b
  rw [hP.2, ← Dynamic.parabolic_baseChange, SubgroupFunctor.range_baseChange]
  change SubgroupFunctor.range jₗ ≤ Dynamic.parabolic ((Gm.baseChangeIso b).inv ≫ bc.map ν)
  rw [show (Gm.baseChangeIso b).inv ≫ bc.map ν = ψ from
    GaloisCocharacterDescent.baseChange_descend K L G ψ hfixed]
  exact hζ

section Align
open LocalGroupIso

variable {S : Scheme.{u}} {A C : GroupScheme S} {U : Over S}

/-- Express conjugacy over the cover in the original point functors. -/
private theorem alignedPoints (φ : LocalGroupIso A C U) (m : (Gm S).toGrp ⟶ C)
    (ν : (Gm S).toGrp ⟶ A)
    (p : Over.mk (𝟙 U.left) ⟶ ((baseChange U.hom).obj A).X)
    (hp : (baseChange U.hom).map ν ≫ (((baseChange U.hom).obj A).innerIso p).hom =
      φ.transportedCocharacter m)
    {Z : Over S} (a : Z ⟶ U) (t : Z ⟶ (Gm S).X) :
    let u := baseChangeBasePointsEquiv U.hom A p
    φ.toFun a ((a ≫ u) * (t ≫ ν.hom.hom) * (a ≫ u)⁻¹) = t ≫ m.hom.hom := by
  have hc : coverPointsEquiv A a (((baseChange U.hom).obj A).constantPoint p (coverTest a)) =
      a ≫ baseChangeBasePointsEquiv U.hom A p := by
    apply Over.OverMorphism.ext
    rw [coverPointsEquiv_left, Over.comp_left, baseChangeBasePointsEquiv_left]
    simp only [constantPoint, Over.comp_left, Over.homMk_left, coverTest, Over.mk_hom]
    exact Category.assoc _ _ _
  have h := φ.transportedCocharacter_coverPoints m a t
  rw [← hp, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
    map_mul, map_mul, map_inv, hc, coverPointsEquiv_comp, MulEquiv.apply_symm_apply] at h
  exact (φ.toFun a).eq_symm_apply.mp h

/-- Correct an identification by a single conjugation. Each new discrepancy
centralizes the cocharacter because both identifications carry it to the same map. -/
private theorem align (φ : LocalGroupIso A C U) (m : (Gm S).toGrp ⟶ C)
    (ν : (Gm S).toGrp ⟶ A) (u : U ⟶ A.X)
    (hu : ∀ {Z : Over S} (a : Z ⟶ U) (t : Z ⟶ (Gm S).X),
      φ.toFun a ((a ≫ u) * (t ≫ ν.hom.hom) * (a ≫ u)⁻¹) = t ≫ m.hom.hom) :
    ∃ ψ : LocalGroupIso A C U,
      (∀ {Z : Over S} (a : Z ⟶ U) (t : Z ⟶ (Gm S).X),
        ψ.toFun a (t ≫ ν.hom.hom) = t ≫ m.hom.hom) ∧
      ∀ (s : U ⟶ U) (g : U ⟶ A.X),
        (∀ {Z : Over S} (a : Z ⟶ U) (x : Z ⟶ A.X),
          φ.toFun a ((a ≫ g) * x * (a ≫ g)⁻¹) = φ.toFun (a ≫ s) x) →
        ∃ v : U ⟶ A.X, v ∈ (torusCentralizer ν).carrier U ∧
          ∀ {Z : Over S} (a : Z ⟶ U) (x : Z ⟶ A.X),
            ψ.toFun a ((a ≫ v) * x * (a ≫ v)⁻¹) = ψ.toFun (a ≫ s) x := by
  let ψ := φ.twist (AutomorphicAction.conjugation (𝟙 A)) u
  have hψ {Z : Over S} (a : Z ⟶ U) (x : Z ⟶ A.X) :
      ψ.toFun a x = φ.toFun a ((a ≫ u) * x * (a ≫ u)⁻¹) := by
    change φ.toFun a ((AutomorphicAction.conjugation (𝟙 A)).act (a ≫ u) x) = _
    rw [AutomorphicAction.conjugation_act, Grp.id_hom_hom, Category.comp_id]
  have hm {Z : Over S} (a : Z ⟶ U) (t : Z ⟶ (Gm S).X) :
      ψ.toFun a (t ≫ ν.hom.hom) = t ≫ m.hom.hom := (hψ a _).trans (hu a t)
  refine ⟨ψ, fun a t => hm a t, ?_⟩
  intro s g hg
  let v := u⁻¹ * g * (s ≫ u)
  have hv {Z : Over S} (a : Z ⟶ U) (x : Z ⟶ A.X) :
      ψ.toFun a ((a ≫ v) * x * (a ≫ v)⁻¹) = ψ.toFun (a ≫ s) x := by
    rw [hψ, hψ, ← hg]
    apply congrArg (φ.toFun a)
    simp only [v, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
    group
  refine ⟨v, ?_, fun a x => hv a x⟩
  rw [mem_torusCentralizer]
  intro Z a t
  apply mul_inv_eq_iff_eq_mul.mp
  apply (ψ.toFun a).injective
  rw [hv, hm, hm]

end Align

end InnerTransfer

open InnerTransfer GaloisCocycle

/-- Transfer any cocharacter by a finite Galois inner identification with
pointwise discrepancies in its centralizer. -/
theorem innerCocharacterTransfer : InnerCocharacterTransferStatement.{u} := by
  intro K _ _ G q B j hj m
  obtain ⟨L, _, _, fin, gal, φ, hφ⟩ := liftedIso q
  obtain ⟨ν, p, hdom, hp⟩ := dominantTransfer q.isQuasiSplit j hj φ hφ m
  obtain ⟨ψ, hm, hψ⟩ := align φ m ν _ (alignedPoints φ m ν p hp)
  refine ⟨ν, L, inferInstance, inferInstance, fin, gal, ψ, hdom, hm, fun σ => ?_⟩
  obtain ⟨g, hg⟩ := hφ σ
  exact hψ (arrow K L σ) g hg

end Langlands.GroupScheme
