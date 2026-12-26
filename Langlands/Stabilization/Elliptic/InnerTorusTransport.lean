import Langlands.Stabilization.Elliptic.RationalCentralizerTorus
import Langlands.Stabilization.Singular.InnerFundamental
import Langlands.GroupScheme.Descent.LocalGaloisInvariant
import Langlands.GroupScheme.HomConjugacy
import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness
import Langlands.Stabilization.Elliptic.RegularTransfer
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Rational transport of centralizer tori along an inner identification

Let `ψ` identify group schemes `J` and `G` over a field `F` after base change to the algebraic
closure, such that every Galois conjugate of `ψ` is conjugate to `ψ` by a point of `G`. If a
point `g` conjugates the image under `ψ` of a rational point `ey` of `J` to a rational point `er`
of `G`, and the centralizers of `ey` and `er` are represented by tori, then the composite of `ψ`
and conjugation by `g` restricts to an isomorphism of these tori that is defined over `F`
(`exists_torusIso`, and `exists_torusIso_of_inner` for strongly regular representatives). -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open _root_.CategoryTheory.Limits _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace InnerTorusTransport

section General

universe u

variable {B S : Scheme.{u}} {b : S ⟶ B} {G₁ G₂ : GroupScheme B}

/-- Base points of a base change, projected to points over the cover. -/
theorem baseChangePointsEquiv_constantPoint (G : GroupScheme B)
    (g₀ : Over.mk (𝟙 S) ⟶ ((GroupScheme.baseChange b).obj G).X) (T : Over S) :
    baseChangePointsEquiv b G T (((GroupScheme.baseChange b).obj G).constantPoint g₀ T) =
      LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T ≫
        baseChangeBasePointsEquiv b G g₀ := by
  have h2 := baseChangePointsEquiv_toUnit_comp_symm (b := b) (G := G)
    (baseChangeBasePointsEquiv b G g₀) T
  rw [MulEquiv.symm_apply_apply] at h2
  refine Eq.trans ?_ h2
  congr 1

/-- The Galois-translated side of an inner twisting, on points. -/
theorem translate_points (e : LocalGroupIso G₁ G₂ (Over.mk b)) (a : S ⟶ S) (ha : a ≫ b = b)
    (T : Over S) (w : (Over.map b).obj T ⟶ G₁.X) :
    baseChangePointsEquiv b G₂ T
      ((baseChangePointsEquiv b G₁ T).symm w ≫
        ((descentBaseChangeIso b a ha G₁).inv ≫
          (GroupScheme.baseChange a).map e.toBaseChangeIso.hom ≫
          (descentBaseChangeIso b a ha G₂).hom).hom.hom) =
      e.toFun (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T ≫
        LocalGroupIso.coverMap b a ha) w := by
  set x := (baseChangePointsEquiv b G₁ T).symm w
  set x' := x ≫ (descentBaseChangeIso b a ha G₁).inv.hom.hom
  have hx : x' ≫ (descentBaseChangeIso b a ha G₁).hom.hom.hom = x := by
    simp only [x', Category.assoc]
    rw [← Grp.comp_hom_hom, Iso.inv_hom_id]
    exact Category.comp_id x
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  erw [LocalGroupIso.compatible_left (e := e) a ha T x']
  refine (e.naturality _ _ _).symm.trans ?_
  refine congrArg₂ (fun (c : (Over.map b).obj T ⟶ Over.mk b)
    (y : (Over.map b).obj T ⟶ G₁.X) => e.toFun c y)
    (LocalGroupIso.testPoint_descent b a ha T) ?_
  rw [← baseChangePointsEquiv_descent, hx]
  exact (baseChangePointsEquiv b G₁ T).apply_symm_apply w

/-- If the Galois conjugate of the base-changed isomorphism along `a` is conjugate to it by
a point, then translating the cover point along `a` conjugates the local isomorphisms. -/
theorem translate_eq_conj (e : LocalGroupIso G₁ G₂ (Over.mk b))
    (φ : (GroupScheme.baseChange b).obj G₁ ≅ (GroupScheme.baseChange b).obj G₂)
    (hφ : φ = e.toBaseChangeIso) (a : S ⟶ S) (ha : a ≫ b = b)
    (h : HomConjugate φ.hom
      ((descentBaseChangeIso b a ha G₁).inv ≫ (GroupScheme.baseChange a).map φ.hom ≫
        (descentBaseChangeIso b a ha G₂).hom)) :
    ∃ v : Over.mk b ⟶ G₂.X, ∀ (T : Over S) (w : (Over.map b).obj T ⟶ G₁.X),
      e.toFun (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T ≫
          LocalGroupIso.coverMap b a ha) w =
        (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T ≫ v) *
          e.toFun (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T) w *
          (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T ≫ v)⁻¹ := by
  obtain ⟨g₀, hg₀⟩ := (homConjugate_iff_points _ _).mp h
  refine ⟨baseChangeBasePointsEquiv b G₂ g₀, fun T w => ?_⟩
  set x := (baseChangePointsEquiv b G₁ T).symm w with hxdef
  have hL : baseChangePointsEquiv b G₂ T (x ≫ φ.hom.hom.hom) =
      e.toFun (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T) w := by
    subst hφ
    exact (LocalGroupIso.toBaseChangeIso_hom_points e T x).trans
      (congrArg _ ((baseChangePointsEquiv b G₁ T).apply_symm_apply w))
  have hR : baseChangePointsEquiv b G₂ T
      (x ≫ ((descentBaseChangeIso b a ha G₁).inv ≫ (GroupScheme.baseChange a).map φ.hom ≫
        (descentBaseChangeIso b a ha G₂).hom).hom.hom) =
      e.toFun (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T ≫
        LocalGroupIso.coverMap b a ha) w := by
    subst hφ
    exact translate_points e a ha T w
  have h1 := congrArg (baseChangePointsEquiv b G₂ T) (hg₀ T x)
  rw [map_mul, map_mul, map_inv, hL, hR, baseChangePointsEquiv_constantPoint] at h1
  exact h1.symm

/-- The translation formula at an arbitrary cover point, from the formula at the canonical
cover points of tests over `S`. -/
theorem translate_eq_conj_comp (e : LocalGroupIso G₁ G₂ (Over.mk b)) (v : Over.mk b ⟶ G₂.X)
    (a : S ⟶ S) (ha : a ≫ b = b)
    (hv : ∀ (T : Over S) (w : (Over.map b).obj T ⟶ G₁.X),
      e.toFun (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T ≫
          LocalGroupIso.coverMap b a ha) w =
        (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T ≫ v) *
          e.toFun (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T) w *
          (LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T ≫ v)⁻¹)
    {Z : Over B} (c : Z ⟶ Over.mk b) (w : Z ⟶ G₁.X) :
    e.toFun (c ≫ LocalGroupIso.coverMap b a ha) w = (c ≫ v) * e.toFun c w * (c ≫ v)⁻¹ := by
  let T : Over S := Over.mk c.left
  let i : (Over.map b).obj T ≅ Z :=
    Over.isoMk (Iso.refl _) (by rw [Iso.refl_hom, Category.id_comp]; exact (Over.w c).symm)
  have hi : i.hom ≫ c = LocalGroupIso.baseChangeTestPoint (U := Over.mk b) T :=
    Over.OverMorphism.ext (Category.id_comp _)
  apply (cancel_epi i.hom).mp
  have h1 := hv T (i.hom ≫ w)
  rw [← hi] at h1
  simp only [Category.assoc] at h1
  rw [e.naturality, e.naturality] at h1
  rw [h1, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]

end General

section Torus

universe v

variable {B : Scheme.{v}} {U : Over B} {J G : GroupScheme B}
  {Ty Tr : CommGroupScheme B} {iy : Ty.toGrp ⟶ J} {ir : Tr.toGrp ⟶ G}
  {ey : 𝟙_ (Over B) ⟶ J.X} {er : 𝟙_ (Over B) ⟶ G.X}

/-- Composition with a homomorphism of group schemes, on points of a test scheme. -/
abbrev pointsHom {H H' : GroupScheme B} (f : H ⟶ H') (Z : Over B) :
    (Z ⟶ H.X) →* (Z ⟶ H'.X) :=
  ((yonedaGrp.map f).app (op Z)).hom

theorem pointsHom_apply {H H' : GroupScheme B} (f : H ⟶ H') (Z : Over B) (x : Z ⟶ H.X) :
    pointsHom f Z x = x ≫ f.hom.hom := rfl

theorem carrier_pointCentralizer (x : 𝟙_ (Over B) ⟶ G.X) (Z : Over B) :
    (G.pointCentralizer x).carrier Z = Subgroup.centralizer {toUnit Z ≫ x} := by
  ext c
  rw [mem_pointCentralizer, Subgroup.mem_centralizer_singleton_iff]

theorem range_pointsHom_of_isRepresentedBy {H : GroupScheme B} {f : H ⟶ G}
    {x : 𝟙_ (Over B) ⟶ G.X} (hf : (G.pointCentralizer x).IsRepresentedBy f) (Z : Over B) :
    (pointsHom f Z).range = Subgroup.centralizer {toUnit Z ≫ x} := by
  rw [← carrier_pointCentralizer, ← hf.2]
  rfl

theorem injective_pointsHom_of_mono {H : GroupScheme B} {f : H ⟶ G} (hf : Mono f.hom.hom)
    (Z : Over B) : Function.Injective (pointsHom f Z) :=
  fun _ _ h => (cancel_mono f.hom.hom).mp h

/-- A multiplicative equivalence maps the centralizer of an element onto the centralizer of
its image. -/
theorem map_centralizer_singleton {A A' : Type*} [Group A] [Group A'] (φ : A ≃* A') (a : A) :
    (Subgroup.centralizer {a}).map φ.toMonoidHom = Subgroup.centralizer {φ a} := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg φ h
  · intro h
    apply φ.injective
    simpa only [map_mul, MulEquiv.apply_symm_apply] using h

/-- A local isomorphism followed by conjugation by the cover point `g`. -/
def conjAt (ψ : LocalGroupIso J G U) (g : U ⟶ G.X) {Z : Over B} (c : Z ⟶ U) :
    (Z ⟶ J.X) ≃* (Z ⟶ G.X) :=
  (ψ.toFun c).trans (MulAut.conj (c ≫ g))

theorem conjAt_apply (ψ : LocalGroupIso J G U) (g : U ⟶ G.X) {Z : Over B} (c : Z ⟶ U)
    (w : Z ⟶ J.X) : conjAt ψ g c w = (c ≫ g) * ψ.toFun c w * (c ≫ g)⁻¹ := rfl

theorem conjAt_toUnit (ψ : LocalGroupIso J G U) (g : U ⟶ G.X)
    (hg : g * ψ.toFun (𝟙 U) (toUnit U ≫ ey) * g⁻¹ = toUnit U ≫ er) {Z : Over B} (c : Z ⟶ U) :
    conjAt ψ g c (toUnit Z ≫ ey) = toUnit Z ≫ er := by
  have hZ : toUnit Z = c ≫ toUnit U := toUnit_unique _ _
  have hn := ψ.naturality c (𝟙 U) (toUnit U ≫ ey)
  rw [Category.comp_id] at hn
  rw [conjAt_apply, hZ, Category.assoc, hn, ← GrpObj.comp_inv, ← MonObj.comp_mul,
    ← MonObj.comp_mul, hg, Category.assoc]

theorem map_range_conjAt (ψ : LocalGroupIso J G U) (g : U ⟶ G.X)
    (hg : g * ψ.toFun (𝟙 U) (toUnit U ≫ ey) * g⁻¹ = toUnit U ≫ er)
    (hy : (J.pointCentralizer ey).IsRepresentedBy iy)
    (hr : (G.pointCentralizer er).IsRepresentedBy ir) {Z : Over B} (c : Z ⟶ U) :
    (pointsHom iy Z).range.map (conjAt ψ g c).toMonoidHom = (pointsHom ir Z).range := by
  rw [range_pointsHom_of_isRepresentedBy hy, range_pointsHom_of_isRepresentedBy hr,
    map_centralizer_singleton, conjAt_toUnit ψ g hg]

/-- The isomorphism of tori at a cover point: `s` corresponds to `t` when the image of `s`
in `G` is the conjugate by `g` of the image under `ψ` of the image of `t` in `J`. -/
def torusAt (ψ : LocalGroupIso J G U) (g : U ⟶ G.X)
    (hg : g * ψ.toFun (𝟙 U) (toUnit U ≫ ey) * g⁻¹ = toUnit U ≫ er)
    (hy : (J.pointCentralizer ey).IsRepresentedBy iy)
    (hr : (G.pointCentralizer er).IsRepresentedBy ir) {Z : Over B} (c : Z ⟶ U) :
    (Z ⟶ Ty.toGrp.X) ≃* (Z ⟶ Tr.toGrp.X) :=
  (MonoidHom.ofInjective (injective_pointsHom_of_mono (f := iy) hy.1 Z)).trans
    (((conjAt ψ g c).subgroupMap _).trans
      ((MulEquiv.subgroupCongr (map_range_conjAt ψ g hg hy hr c)).trans
        (MonoidHom.ofInjective (injective_pointsHom_of_mono (f := ir) hr.1 Z)).symm))

theorem torusAt_comp (ψ : LocalGroupIso J G U) (g : U ⟶ G.X)
    (hg : g * ψ.toFun (𝟙 U) (toUnit U ≫ ey) * g⁻¹ = toUnit U ≫ er)
    (hy : (J.pointCentralizer ey).IsRepresentedBy iy)
    (hr : (G.pointCentralizer er).IsRepresentedBy ir) {Z : Over B} (c : Z ⟶ U)
    (t : Z ⟶ Ty.toGrp.X) :
    torusAt ψ g hg hy hr c t ≫ ir.hom.hom = (c ≫ g) * ψ.toFun c (t ≫ iy.hom.hom) * (c ≫ g)⁻¹ := by
  rw [← pointsHom_apply]
  simp only [torusAt, MulEquiv.trans_apply]
  rw [MonoidHom.apply_ofInjective_symm]
  rfl

/-- The local isomorphism of tori over the cover. -/
def torusIso (ψ : LocalGroupIso J G U) (g : U ⟶ G.X)
    (hg : g * ψ.toFun (𝟙 U) (toUnit U ≫ ey) * g⁻¹ = toUnit U ≫ er)
    (hy : (J.pointCentralizer ey).IsRepresentedBy iy)
    (hr : (G.pointCentralizer er).IsRepresentedBy ir) :
    LocalGroupIso Ty.toGrp Tr.toGrp U where
  toFun c := torusAt ψ g hg hy hr c
  naturality t c s := by
    have := hr.1
    apply (cancel_mono ir.hom.hom).mp
    rw [Category.assoc, torusAt_comp, torusAt_comp]
    simp only [Category.assoc, ψ.naturality, MonObj.comp_mul, GrpObj.comp_inv]

theorem torusIso_isInvariant {S : Scheme.{v}} {b : S ⟶ B}
    (ψ : LocalGroupIso J G (Over.mk b)) (g : Over.mk b ⟶ G.X)
    (hg : g * ψ.toFun (𝟙 _) (toUnit _ ≫ ey) * g⁻¹ = toUnit _ ≫ er)
    (hy : (J.pointCentralizer ey).IsRepresentedBy iy)
    (hr : (G.pointCentralizer er).IsRepresentedBy ir)
    (a : S ⟶ S) (ha : a ≫ b = b) (v : Over.mk b ⟶ G.X)
    (hv : ∀ {Z : Over B} (c : Z ⟶ Over.mk b) (w : Z ⟶ J.X),
      ψ.toFun (c ≫ LocalGroupIso.coverMap b a ha) w = (c ≫ v) * ψ.toFun c w * (c ≫ v)⁻¹) :
    (torusIso (Ty := Ty) (Tr := Tr) ψ g hg hy hr).IsInvariant b a ha := by
  intro Z c s
  have := hr.1
  apply (cancel_mono ir.hom.hom).mp
  change torusAt ψ g hg hy hr (c ≫ LocalGroupIso.coverMap b a ha) s ≫ ir.hom.hom =
    torusAt ψ g hg hy hr c s ≫ ir.hom.hom
  rw [torusAt_comp, torusAt_comp, hv]
  set m := ((c ≫ LocalGroupIso.coverMap b a ha) ≫ g) * (c ≫ v) * (c ≫ g)⁻¹ with hmdef
  have h1 := conjAt_toUnit ψ g hg (c ≫ LocalGroupIso.coverMap b a ha)
  have h2 := conjAt_toUnit ψ g hg c
  rw [conjAt_apply, hv] at h1
  rw [conjAt_apply] at h2
  have h3 : ψ.toFun c (toUnit Z ≫ ey) = (c ≫ g)⁻¹ * (toUnit Z ≫ er) * (c ≫ g) := by
    rw [← h2]; group
  rw [h3] at h1
  have h4 : m * (toUnit Z ≫ er) * m⁻¹ = toUnit Z ≫ er := by
    refine Eq.trans ?_ h1
    simp only [hmdef]
    group
  have hm : m ∈ (pointsHom ir Z).range := by
    rw [range_pointsHom_of_isRepresentedBy hr, Subgroup.mem_centralizer_singleton_iff]
    calc m * (toUnit Z ≫ er) = (m * (toUnit Z ≫ er) * m⁻¹) * m := by group
      _ = (toUnit Z ≫ er) * m := by rw [h4]
  have hx : (c ≫ g) * ψ.toFun c (s ≫ iy.hom.hom) * (c ≫ g)⁻¹ ∈ (pointsHom ir Z).range :=
    ⟨torusAt ψ g hg hy hr c s, torusAt_comp ψ g hg hy hr c s⟩
  obtain ⟨p, hp⟩ := hm
  obtain ⟨q, hq⟩ := hx
  calc ((c ≫ LocalGroupIso.coverMap b a ha) ≫ g) *
        ((c ≫ v) * ψ.toFun c (s ≫ iy.hom.hom) * (c ≫ v)⁻¹) *
        ((c ≫ LocalGroupIso.coverMap b a ha) ≫ g)⁻¹ =
      m * ((c ≫ g) * ψ.toFun c (s ≫ iy.hom.hom) * (c ≫ g)⁻¹) * m⁻¹ := by
        simp only [hmdef]; group
    _ = (c ≫ g) * ψ.toFun c (s ≫ iy.hom.hom) * (c ≫ g)⁻¹ := by
        rw [← hp, ← hq, ← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]

end Torus

section Field

variable {F : Type} [Field F] {J G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "bK" => algebraBaseMap F (AlgebraicClosure F)

/-- Rational points are determined by their images over the algebraic closure. -/
theorem toUnit_comp_injective (H : GroupScheme (Spec (CommRingCat.of F))) :
    Function.Injective
      (fun z : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ H.X => toUnit (Over.mk bK) ≫ z) := by
  have : Epi (algebraBaseMap F K) :=
    inferInstanceAs (Epi (Spec.map (CommRingCat.ofHom (algebraMap F K))))
  intro y z h
  apply Over.OverMorphism.ext
  apply (cancel_epi (algebraBaseMap F K)).mp
  have he := congrArg (fun q : Over.mk bK ⟶ H.X => q.left) h
  have hunit : (toUnit (Over.mk bK)).left = algebraBaseMap F K := by simp
  simpa only [Over.comp_left, hunit] using he

/-- **Rational transport of centralizer tori.** Let `ψ` identify `J` with `G` over the
algebraic closure, inner to the Galois action, let `ty` and `tr` be rational points of tori
`Ty ⊆ J` and `Tr ⊆ G` which represent the centralizers of their images, and let the cover point
`g` conjugate the image under `ψ` of the image of `ty` to the image of `tr`. Then some
isomorphism `Ty ≅ Tr` over the ground field takes `ty` to `tr` and agrees, on points over the
algebraic closure, with the composite of `ψ` and conjugation by `g`. -/
theorem exists_torusIso [IsGalois F K] (ψ : LocalGroupIso J G (Over.mk bK))
    (htw : Singular.IsInnerGeometric K ψ.toBaseChangeIso)
    {Ty Tr : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom Ty.toGrp.X.hom]
    [IsAffineHom Tr.toGrp.X.hom] {iy : Ty.toGrp ⟶ J} {ir : Tr.toGrp ⟶ G}
    {ey : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ J.X}
    {er : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
    (hy : (J.pointCentralizer ey).IsRepresentedBy iy)
    (hr : (G.pointCentralizer er).IsRepresentedBy ir)
    (ty : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ Ty.toGrp.X)
    (tr : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ Tr.toGrp.X)
    (hty : ty ≫ iy.hom.hom = ey) (htr : tr ≫ ir.hom.hom = er) (g : Over.mk bK ⟶ G.X)
    (hg : g * ψ.toFun (𝟙 _) (toUnit _ ≫ ey) * g⁻¹ = toUnit _ ≫ er) :
    ∃ i : Ty.toGrp ≅ Tr.toGrp, ty ≫ i.hom.hom.hom = tr ∧
      ∀ t : Over.mk bK ⟶ Ty.toGrp.X,
        (t ≫ i.hom.hom.hom) ≫ ir.hom.hom = g * ψ.toFun (𝟙 _) (t ≫ iy.hom.hom) * g⁻¹ := by
  have he : ∀ σ : K ≃ₐ[F] K, (torusIso (Ty := Ty) (Tr := Tr) ψ g hg hy hr).IsInvariant bK
      (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) := by
    intro σ
    obtain ⟨v, hv⟩ := translate_eq_conj ψ ψ.toBaseChangeIso rfl (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) (htw σ)
    exact torusIso_isInvariant ψ g hg hy hr _ _ v
      (fun c w => translate_eq_conj_comp ψ v _ _ hv c w)
  have := hr.1
  refine ⟨LocalGroupIso.galoisDescendIso (torusIso ψ g hg hy hr) he, ?_, fun t => ?_⟩
  · apply toUnit_comp_injective
    change toUnit (Over.mk bK) ≫ ty ≫ _ = toUnit (Over.mk bK) ≫ tr
    rw [← Category.assoc, LocalGroupIso.comp_galoisDescendIso_hom _ he (𝟙 _)]
    apply (cancel_mono ir.hom.hom).mp
    change torusAt ψ g hg hy hr (𝟙 _) _ ≫ _ = _
    rw [torusAt_comp, Category.id_comp, Category.assoc, hty, hg, Category.assoc, htr]
  · rw [LocalGroupIso.comp_galoisDescendIso_hom _ he (𝟙 _)]
    change torusAt ψ g hg hy hr (𝟙 _) t ≫ _ = _
    rw [torusAt_comp, Category.id_comp]

/-- **Rational transport of the torus of a strongly regular representative.** Let `e` identify
`J` with `G` over the algebraic closure, inner to the Galois action, let `y` and `r` be
strongly regular elliptic representatives of `J` and `G`, and let `g` conjugate the image
under `e` of the point of `y` to the point of `r` over the algebraic closure. Then some
isomorphism over the ground field from the torus of `y` to the torus of `r` takes the point of
`y` to the point of `r` and agrees, on points over the algebraic closure, with the composite
of `e` and conjugation by `g`. -/
theorem exists_torusIso_of_inner [PerfectField F] (e : InnerIdentification J G)
    (htw : Singular.IsInnerGeometric K e.ψ.toBaseChangeIso)
    (y : StrongRepresentative F J) (r : StrongRepresentative F G) (g : Lie.AffinePoints G K)
    (hg : g * e.ψ.toFun (𝟙 _) (extendSection F J K y.element) * g⁻¹ =
      extendSection F G K r.element) :
    ∃ i : y.a.torus ≅ r.a.torus,
      rationalPoints.map (CommGroupScheme.groupHom i.hom) y.t = r.t ∧
      ∀ t : Lie.AffinePoints y.a.torus.toGrp K,
        GroupScheme.affinePointsTarget y.a.torus.toGrp
          (CommGroupScheme.groupHom i.hom ≫ r.a.inclusion) (CommAlgCat.of F K) t =
        g * e.ψ.toFun (𝟙 _) (GroupScheme.affinePointsTarget y.a.torus.toGrp
          y.a.inclusion (CommAlgCat.of F K) t) * g⁻¹ := by
  have : IsAffineHom y.a.torus.toGrp.X.hom :=
    (IsTorus.isConnectedReductive_of_fieldSplitting y.a.isMaximal.1).isAffineHom
  have : IsAffineHom r.a.torus.toGrp.X.hom :=
    (IsTorus.isConnectedReductive_of_fieldSplitting r.a.isMaximal.1).isAffineHom
  obtain ⟨i, hi1, hi2⟩ := exists_torusIso (F := F) e.ψ htw y.centralizer r.centralizer
    y.t r.t rfl rfl g hg
  refine ⟨RationalCentralizer.commIso i, hi1, fun t => ?_⟩
  rw [affinePointsTarget_apply, affinePointsTarget_apply, Grp.comp_hom_hom, ← Category.assoc]
  exact hi2 t

end Field

end InnerTorusTransport

end Langlands.Stabilization.Elliptic
