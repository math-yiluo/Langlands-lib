import Langlands.AbelianScheme.CurveJacobianPair
import Langlands.AbelianScheme.PicardIdentityComponent
import Langlands.GroupScheme.RelativeIdentityComponent.OpenConstruction
import Langlands.GroupScheme.RelativeIdentityComponent.UnderlyingSet
import WeilConjectures.AlgebraicGeometry.Picard.DegreeDecomposition

/-! # The Jacobian of a curve is the identity component of its Picard scheme -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.GroupScheme

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

/-- An abelian variety `J` representing the degree-zero Picard functor `Pic⁰_{C/k}`, by a
representation respecting the group laws, is isomorphic as a commutative group scheme to the
identity component `P` of the Picard scheme. -/
theorem nonempty_iso_of_representableBy_picardFunctorDegree_zero [SmoothOfRelativeDimension 1 c] [IsProper c]
    (J : AbelianScheme (Spec (.of k))) (r : (picardFunctorDegree c 0).obj.RepresentableBy J.X)
    (hr : IsPicardZeroMul c r) (P : CommGroupScheme (Spec (.of k)))
    (hP : IsPicardIdentityComponent c P) : Nonempty (J.toCommGroupScheme ≅ P) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  obtain ⟨Q, e, i, he, hi⟩ := hP
  let incl := (picardFunctorDegreeι c 0).hom
  -- the morphism `J ⟶ Q` induced by the inclusion `Pic⁰_{C/k} ⊆ Pic_{C/k}`
  let j : J.X ⟶ Q.X := e.homEquiv.symm (incl.app _ (r.homEquiv (𝟙 J.X)))
  have hj {T : Over (Spec (.of k))} (a : T ⟶ J.X) :
      e.homEquiv (a ≫ j) = incl.app _ (r.homEquiv a) := by
    rw [e.homEquiv_comp, Equiv.apply_symm_apply, ← NatTrans.naturality_apply,
      ← r.homEquiv_comp, Category.comp_id]
  have hjmono {T : Over (Spec (.of k))} (a b : T ⟶ J.X) (hab : a ≫ j = b ≫ j) : a = b := by
    apply r.homEquiv.injective
    apply injective_picardFunctorDegreeι_app c 0
    rw [← hj, ← hj, hab]
  have : IsMonHom j := by
    refine isMonHom_of_isPicardMul c e he r hr
      (fun L M hL hM ↦ by simpa using mul_mem_picardSubfunctorDegree c hL hM) j
      (fun {T} L hL ↦ ?_)
    apply e.homEquiv.injective
    rw [hj, Equiv.apply_symm_apply]
    erw [Equiv.apply_symm_apply]
    exact picardFunctorDegreeι_app_toSheafify c 0 ⟨L, hL⟩
  let jG : J.toGrp ⟶ Q.toGrp := Grp.homMk j
  let iG := CommGroupScheme.groupHom i
  have : IsOpenImmersion iG.hom.hom.left := hi.isOpenImmersion
  -- `J` is geometrically connected, so `j` factors through the identity component
  have hrange : Set.range jG.hom.hom.left ⊆ Set.range iG.hom.hom.left := by
    rw [hi.range_eq_underlyingSet]
    exact (RelativeIdentityComponent.inRelativeIdentityComponent_iff_range_subset _ _).mp
      (RelativeIdentityComponent.inRelativeIdentityComponent_of_geometricallyConnected _
        jG.hom.hom η[J.X] (IsMonHom.one_hom j))
  let y : J.toGrp ⟶ P.toGrp := IdentityComponent.liftHom iG jG hrange
  have hy : y.hom.hom ≫ iG.hom.hom = j := congrArg (fun f ↦ f.hom.hom)
    (IdentityComponent.liftHom_fac iG jG hrange)
  -- the degree of the universal class on `Q`
  let δ := picardDegree c (e.homEquiv (𝟙 Q.X))
  have hδ {T : Over (Spec (.of k))} (a : T ⟶ Q.X) (t : T.left) :
      picardDegree c (e.homEquiv a) t = δ (a.left t) := by
    rw [e.homEquiv_eq, picardDegree_map]
  have hδj (p : J.X.left) : δ (j.left p) = 0 := by
    rw [← hδ, ← Category.id_comp j, hj]
    exact picardDegree_picardFunctorDegreeι c 0 _ p
  -- the degree vanishes on the identity component
  have hδi (q : Q.X.left) (hq : q ∈ Set.range iG.hom.hom.left) : δ q = 0 := by
    rw [hi.range_eq_underlyingSet] at hq
    obtain ⟨s, z, hz, rfl⟩ := hq
    let b := (Spec (.of k)).fromSpecResidueField s
    let jR := (GroupScheme.baseChange b).map jG
    have hloc : IsLocallyConstant (δ ∘ Q.X.hom.fiberι s) :=
      (isLocallyConstant_picardDegree c _).comp_continuous (Q.X.hom.fiberι s).continuous
    have h₁ := hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hz
      mem_connectedComponent
    refine h₁.trans ?_
    have hpt : jR.hom.hom.left (IdentityComponent.identityPoint
        (RelativeIdentityComponent.residueFiber J.toGrp s)) =
        IdentityComponent.identityPoint (RelativeIdentityComponent.residueFiber Q.toGrp s) :=
      congrArg (fun f ↦ f.left (IdentityComponent.basePoint _)) (IsMonHom.one_hom jR.hom.hom)
    have hfib := congrArg (fun f ↦ f (IdentityComponent.identityPoint
        (RelativeIdentityComponent.residueFiber J.toGrp s)))
      (RelativeIdentityComponent.residueFiberPoint_fiberι Q.toGrp jG.hom.hom s)
    rw [← hpt]
    exact (congrArg δ hfib).trans (hδj _)
  -- the universal point of `P` has degree zero, hence comes from `Pic⁰_{C/k}`
  obtain ⟨σ, hσ⟩ := exists_picardFunctorDegreeι_app_eq c 0 (e.homEquiv iG.hom.hom)
    (fun t ↦ by rw [hδ]; exact hδi _ ⟨t, rfl⟩)
  let z : P.X ⟶ J.X := r.homEquiv.symm σ
  have hz : z ≫ j = iG.hom.hom := by
    apply e.homEquiv.injective
    rw [hj, Equiv.apply_symm_apply, hσ]
  have h₁ : y.hom.hom ≫ z = 𝟙 _ := hjmono _ _ (by rw [Category.assoc, hz, hy, Category.id_comp])
  have h₂ : z ≫ y.hom.hom = 𝟙 _ := by
    rw [← cancel_mono iG.hom.hom, Category.assoc, hy, hz, Category.id_comp]
  let φ : J.toGrp ≅ P.toGrp := Grp.mkIso ⟨y.hom.hom, z, h₁, h₂⟩
    (IsMonHom.one_hom y.hom.hom) (IsMonHom.mul_hom y.hom.hom)
  exact ⟨Iso.mk (Additive.ofMul φ.hom) (Additive.ofMul φ.inv)
    (congrArg Additive.ofMul φ.hom_inv_id) (congrArg Additive.ofMul φ.inv_hom_id)⟩

/-- **The Jacobian is `Pic⁰`.** For a smooth proper curve `c : C ⟶ Spec k` with a Jacobian pair
`(J, F)` and the identity component `P` of its Picard scheme, `J` and `P` are isomorphic as
commutative group schemes. -/
theorem IsCurveJacobianPair.nonempty_iso_of_isPicardIdentityComponent
    [SmoothOfRelativeDimension 1 c] [IsProper c] {J : AbelianScheme (Spec (.of k))}
    {F : pullback c c ⟶ J.X.left} (hJ : IsCurveJacobianPair c J F)
    {P : CommGroupScheme (Spec (.of k))} (hP : IsPicardIdentityComponent c P) :
    Nonempty (J.toCommGroupScheme ≅ P) := by
  obtain ⟨r, hr, -⟩ := hJ
  exact nonempty_iso_of_representableBy_picardFunctorDegree_zero c J r hr P hP

end Langlands.AbelianScheme
