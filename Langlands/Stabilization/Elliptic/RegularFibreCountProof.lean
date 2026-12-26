import Langlands.Stabilization.Elliptic.RegularFibreCount
import Langlands.Stabilization.Elliptic.RegularClassCountProof
import Langlands.Stabilization.Elliptic.KottwitzGroupProof
import Langlands.Stabilization.Elliptic.AdelicFibreProof
import Langlands.Stabilization.Elliptic.RationalImageProof
import Langlands.Stabilization.Elliptic.InnerTorusTransport
import Langlands.Stabilization.Singular.InnerFundamentalProof
import Langlands.Stabilization.Singular.GeometricTwistProof
import Langlands.Stabilization.Singular.CentreTransportProof
import Langlands.GroupScheme.Rational.NumberFieldFiniteGaloisRepresentative
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeGeometry
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.AlgebraicGeometry.PointTopology.AffineProductRingTopologyProof
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.AlgebraicExtensionReflection
import Langlands.GroupScheme.Derived.AnnihilationCommutativeProof
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.RepresentedSubgroupTransport

/-! # Rational fibres in an inner form and the reference torus -/

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section Field

variable {F : Type} [Field F] {J G : GroupScheme (Spec (CommRingCat.of F))}

/-- The derived group of a `Choice` of `J` is simply connected as soon as the derived group
of some `Choice` of a group `G` identified with `J` over the algebraic closure is. -/
private theorem isSimplyConnected_derived_of_inner' (e : InnerIdentification J G) (b : Choice F J)
    (c : Choice F G) (hc : IsSimplyConnected c.derived) : IsSimplyConnected b.derived := by
  have hJ := b.isCover.isConnectedReductive
  have hG := c.isCover.isConnectedReductive
  have := hJ.isAffineHom
  have := hG.isAffineHom
  have hb := b.isCover.isDerivedSubgroup.baseChange_algebra (AlgebraicClosure F)
  have hc' := c.isCover.isDerivedSubgroup.baseChange_algebra (AlgebraicClosure F)
  let φ := e.ψ.toBaseChangeIso
  let i := hb.isRepresentedBy.isoOfComap hc'.isRepresentedBy φ (derivedSubgroup_comap_iso φ)
  have h1 := isSimplyConnectedFieldExtension F (AlgebraicClosure F) c.derived hc
  exact IsSimplyConnected.of_algebraicExtension (K := AlgebraicClosure F) (h1.of_iso i)

end Field

variable {F : Type} [Field F] [NumberField F]
local notation "S₀" => Spec (CommRingCat.of F)
local notation "K" => AlgebraicClosure F
local notation "U" => GaloisCocycle.cover F K
local notation "Γ" => Gal(K/F)

private theorem fixedPoint (X : Over S₀) [IsAffine X.left] (p : U ⟶ X)
    (hp : ∀ σ : Γ, GaloisCocycle.arrow F K σ ≫ p = p) : ∃ s : S₀ ⟶ X.left,
      s ≫ X.hom = 𝟙 S₀ := by
  let t := affineSchemePointEquiv F X K p
  have ha (x : AffineCoordinateRing F X) : t.toAlgHom x ∈ Set.range (algebraMap F K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have h := affineSchemePointEquiv_changeRing F X K K σ.toAlgHom p
    rw [show RingPoint.changeRing σ.toAlgHom p = p from hp σ] at h
    exact congrArg (fun a => a.toAlgHom x) h.symm
  choose f hf using ha
  let q : AffineCoordinateRing F X →ₐ[F] F :=
    { toFun := f
      map_one' := (algebraMap F K).injective (by simp [hf])
      map_mul' := fun a b => (algebraMap F K).injective (by simp [hf])
      map_zero' := (algebraMap F K).injective (by simp [hf])
      map_add' := fun a b => (algebraMap F K).injective (by simp [hf])
      commutes' := fun a => (algebraMap F K).injective (by simp [hf]) }
  let s := (affineSchemePointEquiv F X F).symm (AlgPoint.algHomEquiv.symm q)
  refine ⟨s.left, ?_⟩
  rw [Over.w]
  change Spec.map (CommRingCat.ofHom (algebraMap F F)) = _
  exact Spec.map_id _

private theorem trivialOnClosure {H : GroupScheme S₀} [IsAffineHom H.X.hom]
    (ξ : Cocycle H U) (g : Lie.AffinePoints H K)
    (hg : ∀ σ : Γ, GaloisCocycle.value ξ σ = g * (Lie.affineMap H σ.toAlgHom g)⁻¹) :
    ξ.IsTrivial := by
  obtain ⟨hs,hf,hq⟩ := fieldExtension_fpqc F K
  let : Surjective (U).hom := hs
  let : Flat (U).hom := hf
  let : QuasiCompact (U).hom := hq
  let : IsAffine (U).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of K)))
  let X := CocycleTorsor.torsor ξ
  let : ModObj H.X X := CocycleTorsor.modObj ξ
  let x := CocycleTorsor.point ξ
  let p : U ⟶ X := (g⁻¹ : U ⟶ H.X) • x
  have hp (σ : Γ) : GaloisCocycle.arrow F K σ ≫ p = p := by
    let a := GaloisCocycle.arrow F K σ
    have ht := CocycleTorsor.toFun_smul_point ξ (𝟙 _) a
    change GaloisCocycle.value ξ σ • (a ≫ x) = 𝟙 _ ≫ x at ht
    rw [Category.id_comp, hg] at ht
    change a ≫ ((g⁻¹ : U ⟶ H.X) • x) = (g⁻¹ : U ⟶ H.X) • x
    rw [ModObj.comp_smul, GrpObj.comp_inv]
    conv_rhs => rw [← ht, ← mul_smul, inv_mul_cancel_left]
    rfl
  obtain ⟨s,h⟩ := fixedPoint X p hp
  exact Cocycle.isTrivial_of_torsor_section (CocycleTorsor.isIso_leftSMul ξ) ξ x
    (CocycleTorsor.toFun_smul_point ξ) s h

variable {J G : GroupScheme (Spec (CommRingCat.of F))}

private noncomputable def pointMapK {A B : GroupScheme S₀} (f : A ⟶ B) :
    Lie.AffinePoints A K →* Lie.AffinePoints B K :=
  GroupScheme.affinePointsTarget A f (CommAlgCat.of F K)

private noncomputable def galMap (A : GroupScheme S₀) (σ : Γ) :
    Lie.AffinePoints A K →* Lie.AffinePoints A K := Lie.affineMap A σ.toAlgHom

section
omit [NumberField F]

private theorem push_comp {L : GroupScheme S₀} (f : J ⟶ G) (q : G ⟶ L)
    (x : Lie.AffinePoints J K) : pointMapK q (pointMapK f x) = pointMapK (f ≫ q) x :=
  Category.assoc x f.hom.hom q.hom.hom

private theorem push_conj {D : CommGroupScheme S₀} (q : G ⟶ D.toGrp)
    (g x : Lie.AffinePoints G K) : pointMapK q (g * x * g⁻¹) = pointMapK q x := by
  have comm (y z : U ⟶ D.toGrp.X) : y * z = z * y := mul_comm y z
  rw [map_mul, map_mul, map_inv, comm (pointMapK q g) (pointMapK q x), mul_inv_cancel_right]

private theorem push_galois (q : J ⟶ G) (σ : Γ) (x : Lie.AffinePoints J K) :
    galMap G σ (pointMapK q x) = pointMapK q (galMap J σ x) :=
  (Category.assoc (GaloisCocycle.arrow F K σ) x q.hom.hom).symm

end

private theorem kernelTransport (a : Choice F J) (b : Choice F G)
    (hr : IsConnectedReductive G) (hsc : IsSimplyConnected b.derived)
    (ψ : Lie.AffinePoints J K ≃* Lie.AffinePoints G K)
    (hψ : ∀ σ : Γ, ∃ u : Lie.AffinePoints G K, ∀ x,
      galMap G σ (ψ x) = u * ψ (galMap J σ x) * u⁻¹)
    (i : a.torus.toGrp ⟶ b.torus.toGrp) (g : Lie.AffinePoints G K)
    (hi : ∀ t, pointMapK b.inclusion (pointMapK i t) = g * ψ (pointMapK a.inclusion t) * g⁻¹)
    (c : NumberFieldHasseKernel F a.torus.toGrp) :
    NumberFieldHasseKernel.map a.inclusion c = NumberFieldHasseKernel.trivial →
    NumberFieldHasseKernel.map b.inclusion (NumberFieldHasseKernel.map i c) =
      NumberFieldHasseKernel.trivial := by
  obtain ⟨D,q,_,hD,_,_,_,hq⟩ := regularTorusQuotient b hr hsc
  let : IsAffineHom D.toGrp.X.hom := hD.isConnectedReductive_of_fieldSplitting.isAffineHom
  revert c
  refine Quot.ind ?_
  rintro ⟨ξ,hξ⟩
  change NumberFieldHasseKernel.map a.inclusion (NumberFieldHasseKernel.mk ξ hξ) =
    NumberFieldHasseKernel.trivial → NumberFieldHasseKernel.map b.inclusion
      (NumberFieldHasseKernel.map i (NumberFieldHasseKernel.mk ξ hξ)) = NumberFieldHasseKernel.trivial
  rw [NumberFieldHasseKernel.map_mk, NumberFieldHasseKernel.mk_eq_trivial_iff]
  rintro ⟨x,hx⟩
  apply hq
  rw [NumberFieldHasseKernel.map_mk, NumberFieldHasseKernel.map_mk,
    NumberFieldHasseKernel.map_mk, NumberFieldHasseKernel.mk_eq_trivial_iff]
  let y : Lie.AffinePoints J K := x
  apply trivialOnClosure _ (pointMapK q (ψ y))
  intro σ
  obtain ⟨u,hu⟩ := hψ σ
  have h := hx (𝟙 _) (GaloisCocycle.arrow F K σ)
  rw [Category.id_comp] at h
  have he : pointMapK a.inclusion (GaloisCocycle.value ξ σ) = y * (galMap J σ y)⁻¹ := h
  change pointMapK q (pointMapK b.inclusion (pointMapK i (GaloisCocycle.value ξ σ))) =
    pointMapK q (ψ y) * (galMap D.toGrp σ (pointMapK q (ψ y)))⁻¹
  rw [hi, push_conj, he, push_galois, hu, push_conj, map_mul, map_inv, map_mul, map_inv]

private theorem kernelId (c : NumberFieldHasseKernel F G) :
    NumberFieldHasseKernel.map (𝟙 G) c = c := by
  revert c
  refine Quot.ind ?_
  rintro ⟨ξ,hξ⟩
  change NumberFieldHasseKernel.map (𝟙 G) (NumberFieldHasseKernel.mk ξ hξ) =
    NumberFieldHasseKernel.mk ξ hξ
  rw [NumberFieldHasseKernel.map_mk]
  have he : ξ.map (𝟙 G) = ξ := by
    cases ξ
    simp only [Cocycle.map]
    congr 1
  have hz : (⟨_,hξ.map (𝟙 G)⟩ : {w : Cocycle G U // w.LocallyTrivial}) =
      ⟨ξ,hξ⟩ := Subtype.ext he
  exact congrArg (fun z => NumberFieldHasseKernel.mk z.1 z.2) hz

private theorem reverseConj {A B : Type*} [Group A] [Group B] (ψ : A ≃* B)
    (g : B) (x : A) (y : B) (h : y = g * ψ x * g⁻¹) :
    x = ψ.symm g⁻¹ * ψ.symm y * (ψ.symm g⁻¹)⁻¹ := by
  apply ψ.injective
  simp only [map_mul, map_inv, ψ.apply_symm_apply, h]
  group

private theorem relativeEquiv (a : Choice F J) (b : Choice F G)
    (hJ : IsConnectedReductive J) (hG : IsConnectedReductive G)
    (ha : IsSimplyConnected a.derived) (hb : IsSimplyConnected b.derived)
    (e : InnerIdentification J G) (i : a.torus ≅ b.torus) (g : Lie.AffinePoints G K)
    (hi : ∀ t, pointMapK b.inclusion (pointMapK (CommGroupScheme.groupHom i.hom) t) =
      g * e.ψ.toFun (𝟙 _) (pointMapK a.inclusion t) * g⁻¹) :
    Nonempty (NumberFieldHasseKernel.Relative (F := F) a.inclusion ≃
      NumberFieldHasseKernel.Relative (F := F) b.inclusion) := by
  let ψ : Lie.AffinePoints J K ≃* Lie.AffinePoints G K := e.ψ.toFun (𝟙 _)
  let f := CommGroupScheme.groupHom i.hom
  let j := CommGroupScheme.groupHom i.inv
  have fj : f ≫ j = 𝟙 _ := by
    change CommGroupScheme.groupHom (i.hom ≫ i.inv) = _
    rw [i.hom_inv_id]
    rfl
  have jf : j ≫ f = 𝟙 _ := by
    change CommGroupScheme.groupHom (i.inv ≫ i.hom) = _
    rw [i.inv_hom_id]
    rfl
  have forward := kernelTransport a b hG hb ψ e.inner f g hi
  have back : ∀ c : NumberFieldHasseKernel F b.torus.toGrp,
      NumberFieldHasseKernel.map b.inclusion c = NumberFieldHasseKernel.trivial →
      NumberFieldHasseKernel.map a.inclusion (NumberFieldHasseKernel.map j c) =
        NumberFieldHasseKernel.trivial := by
    apply kernelTransport b a hJ ha ψ.symm _ j (ψ.symm g⁻¹)
    · intro t
      apply reverseConj ψ
      have h := hi (pointMapK j t)
      change pointMapK b.inclusion (pointMapK f (pointMapK j t)) = _ at h
      rw [push_comp j f, jf, show pointMapK (𝟙 b.torus.toGrp) t = t from Category.comp_id t] at h
      exact h
    · intro σ
      obtain ⟨u,hu⟩ := e.inner σ
      refine ⟨ψ.symm u⁻¹, fun x => reverseConj ψ u _ _ ?_⟩
      have h := hu (ψ.symm x)
      change galMap G σ (ψ (ψ.symm x)) = _ at h
      rw [ψ.apply_symm_apply] at h
      exact h
  refine ⟨⟨fun c => ⟨_,forward c.1 c.2⟩, fun c => ⟨_,back c.1 c.2⟩, ?_, ?_⟩⟩
  · intro c
    apply Subtype.ext
    change NumberFieldHasseKernel.map j (NumberFieldHasseKernel.map f c.1) = c.1
    rw [← hasseKernel_map_comp, fj, kernelId]
  · intro c
    apply Subtype.ext
    change NumberFieldHasseKernel.map f (NumberFieldHasseKernel.map j c.1) = c.1
    rw [← hasseKernel_map_comp, jf, kernelId]

private theorem fibreAt (S : RegularSetting F G) (z : StrongClass F S.J)
    (a : AdelicClasses F G (S.e.image z)) (r : StrongRepresentative F G)
    (hx : ConjClasses.mk (extendSection F G K r.element) = S.e.image z)
    (ha : ConjClasses.mk (extendSection F G (Adeles F) r.element) = a.val) :
    Nonempty (S.Fibre z a ≃ NumberFieldHasseKernel.Relative (F := F) r.a.inclusion) := by
  have : IsAffineHom G.X.hom := S.reductive.isAffineHom
  have : Smooth r.a.torus.toGrp.X.hom := r.a.isMaximal.1.smooth
  have : GeometricallyConnected r.a.torus.toGrp.X.hom :=
    r.a.isMaximal.1.isRelativeTorus.geometricallyConnected
  have he : localize F G (S.e.image z) (rationalClass F G (S.e.image z) r.element hx) =
      a := Subtype.ext ha
  rw [← he]
  exact adelicFibre F G (S.e.image z) r.element hx _ r.a.inclusion r.centralizer

/-- The fibre count in the inner form from the inner-twisting inputs: the comparison of the
dual-centre factors and the Galois-inner geometric identification. -/
theorem regularFibreCount_of_inputs
    (htwist : Singular.GeometricTwistStatement)
    (hcentre : Singular.CentreTransportStatement) : RegularFibreCountStatement := by
  intro hs F _ _ G S z
  have htw := (htwist F S.J G S.quasi.isConnectedReductive S.reductive S.e).1
  have hsc : IsSimplyConnected z.rep.a.derived :=
    isSimplyConnected_derived_of_inner' S.e z.rep.a S.a S.sc
  have htau : groupTau z.rep.a = groupTau S.a := by
    obtain ⟨-, e, he, -⟩ := Singular.innerFundamental.{0} F (AlgebraicClosure F) S.J G z.rep.a S.a
      S.e.ψ.toBaseChangeIso htw
    let L : (centreAction z.rep.a).Equiv (centreAction S.a) :=
      Representation.Equiv.mk e (fun σ => LinearMap.ext (he.2 σ))
    exact ((hcentre F _ _ (centreAction z.rep.a) (centreAction S.a)
      (centreAction_open z.rep.a) (centreAction_open S.a) L).2.2).symm
  obtain ⟨hR,hC,_,hc,hquot⟩ := regularClassCount hs z.rep.a S.quasi.isConnectedReductive hsc
  refine ⟨hC, (kottwitzGroup_exact z.rep.a z.rep.elliptic).2.2.1, ?_, ?_⟩
  · rw [← htau, ← hc]
    exact hquot z.rep.elliptic
  intro a r ha
  have : IsAffineHom G.X.hom := S.reductive.isAffineHom
  have : Smooth G.X.hom := S.reductive.smooth
  have hx : ConjClasses.mk (extendSection F G (AlgebraicClosure F) r.element) = S.e.image z := by
    apply (rationalImage F G).1
    have hloc := (localize F G r.stable (rationalClass F G r.stable r.element rfl)).property
    exact hloc.symm.trans ((congrArg (fromAdeles F G) ha).trans a.property)
  obtain ⟨c, hc'⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx)
  change _ = S.e.ψ.toFun (𝟙 _) (extendSection F S.J (AlgebraicClosure F) z.rep.element) at hc'
  obtain ⟨i, -, hi⟩ := InnerTorusTransport.exists_torusIso_of_inner S.e htw z.rep r c⁻¹
    (by rw [inv_inv, ← hc']; group)
  obtain ⟨θ⟩ := relativeEquiv z.rep.a r.a S.quasi.isConnectedReductive S.reductive hsc
    (isSimplyConnected_derived_of_inner' (InnerIdentification.refl G) r.a S.a S.sc) S.e i c⁻¹
    (fun t => (push_comp _ _ t).trans (hi t))
  obtain ⟨φ⟩ := fibreAt S z a r hx ha
  let e := φ.trans θ.symm
  exact ⟨Finite.of_injective e e.injective, ⟨φ⟩, (Nat.card_congr e).trans hc⟩

/-- **The fibre count in an inner form** (Kottwitz 1986, (9.6.2), (9.6.3) and the lemma on
p. 395), with the torus duality `TorusShaDualityStatement` as the hypothesis of the statement. -/
theorem regularFibreCount : RegularFibreCountStatement :=
  regularFibreCount_of_inputs Singular.GeometricTwist.geometricTwist Singular.centreTransport

end Langlands.Stabilization.Elliptic
