import Langlands.Endoscopy.Cover.PinnedExtension
import Langlands.Endoscopy.Cover.CoveredLGroupProof
import Langlands.Endoscopy.MW.MatrixCentreProof
import Langlands.Endoscopy.MW.PinnedTwistProof
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Constructing the ordinary pinned extension and identifying its analytic centre -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality MW
open GroupScheme.AlgebraicFundamentalGroup Parameter Nonstandard Ngo Multiplicative
open _root_.Representation
open _root_.Topology
open scoped _root_.CategoryTheory.MonObj

attribute [local instance] geometricAffine

namespace PinnedExtension

section Lattice

variable {Γ M : Type} [Group Γ] [AddCommGroup M]
  (D : BasedDatum.{0,0,0}) {ρ : Representation ℤ Γ D.Y} {τ : Representation ℤ Γ M}
  (f : IntertwiningMap ρ τ) (hf : Function.Surjective f)
  (hk : LinearMap.ker f.toLinearMap = D.datum.corootSpan ℤ)

/-- The full coroot annihilator, without taking Galois invariants. -/
private def pull (hk : LinearMap.ker f.toLinearMap = D.datum.corootSpan ℤ) :
    AnalyticDual τ →* dualCentre D where
  toFun z := ⟨(AnalyticDual.character τ z).comp f.toLinearMap.toAddMonoidHom.toMultiplicative,
    fun i => by
      have hz : f.toLinearMap (D.datum.coroot i) = 0 := by
        rw [← LinearMap.mem_ker, hk]
        exact (D.datum.corootSpanMem ℤ i).property
      change (AnalyticDual.character τ z) (ofAdd (f.toLinearMap (D.datum.coroot i))) = 1
      rw [hz, ofAdd_zero, map_one]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

include hf in
private theorem pull_bijective : Function.Bijective (pull D f hk) := by
  constructor
  · intro z t he
    apply (AnalyticDual.character τ).injective
    apply MonoidHom.ext
    intro x
    obtain ⟨y, hy⟩ := hf x.toAdd
    rw [← ofAdd_toAdd x, ← hy]
    exact DFunLike.congr_fun (congrArg Subtype.val he) (ofAdd y)
  · intro z
    let g : D.Y →ₗ[ℤ] Additive ℂˣ := z.val.toAdditiveRight.toIntLinearMap
    have hg : LinearMap.ker f.toLinearMap ≤ LinearMap.ker g := by
      rw [hk]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact congrArg Additive.ofMul (z.property i)
    let l := f.toLinearMap.liftOfSurjective hf ⟨g, hg⟩
    refine ⟨(AnalyticDual.character τ).symm l.toAddMonoidHom.toMultiplicativeLeft,
      Subtype.ext (MonoidHom.ext fun y => ?_)⟩
    exact congrArg Additive.toMul (LinearMap.equivOfSurjective_apply hf hg (m := y.toAdd))

private theorem pull_action (a : Γ →* D.datum.Aut)
    (s : Γ →* basedAutomorphisms D.datum D.base)
    (hw : ∀ σ, ∃ w : D.datum.weylGroup, w.val * a σ = (s σ).val)
    (ha : ∀ σ, (a σ).coweightMap = ρ σ⁻¹) (σ : Γ) (z : AnalyticDual τ) :
    dualAction D (s σ).val (pull D f hk z).val = (pull D f hk (σ • z)).val := by
  obtain ⟨w, hwσ⟩ := hw σ
  rw [← hwσ, map_mul, MulAut.mul_apply]
  have he : dualAction D (a σ) (pull D f hk z).val = (pull D f hk (σ • z)).val := by
    apply MonoidHom.ext
    intro y
    change AnalyticDual.character τ z (ofAdd (f ((a σ).coweightMap y.toAdd))) =
      AnalyticDual.character τ z (ofAdd (τ σ⁻¹ (f y.toAdd)))
    rw [ha, f.isIntertwining]
  rw [he]
  exact dualAction_weyl_dualCentre D w (pull D f hk (σ • z))

end Lattice

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
  {q : W →ₜ* Gal(AlgebraicClosure F/F)} {θ : G ≅ G} (C : MatrixChart d q θ)

/-- Use the same closed representation with trivial action of an auxiliary
source group to test continuity on that source. -/
private def trivialChart (B : Type) [Group B] [TopologicalSpace B] :
    MatrixChart d (1 : B →ₜ* Gal(AlgebraicClosure F/F)) θ where
  L := {
    n := C.L.n
    group := C.L.dual.prod ⊤
    connected := by
      convert C.L.connected using 1
      ext g
      exact and_iff_left (Subgroup.mem_top (1 : B))
    twist := C.L.twist
    twist_conj := fun x hx => ⟨by
      have h := C.L.twist_conj (x.1,1) hx.1
      change (C.L.twist * x.1 * C.L.twist⁻¹, (1 : W)) ∈ C.L.group
      simpa only [Prod.mk_mul_mk, Prod.inv_mk, one_mul, inv_one] using h, trivial⟩
    twist_conj_inv := fun x hx => ⟨by
      have h := C.L.twist_conj_inv (x.1,1) hx.1
      change (C.L.twist⁻¹ * x.1 * C.L.twist, (1 : W)) ∈ C.L.group
      simpa only [Prod.mk_mul_mk, Prod.inv_mk, one_mul, inv_one] using h, trivial⟩ }
  R := C.R
  closed := C.closed
  faithful := C.faithful
  σ := 1
  continuous := continuous_const
  mem g _ := by
    change (g ∈ C.L.dual ∧ _ ∈ (⊤ : Subgroup B)) ↔
      g * (1 : ComplexGL C.L.n)⁻¹ ∈ C.R.rationalMatrix.range
    simp [C.dual_eq]
  weil _ x := by
    change 1 * C.R.rationalMatrix x * (1 : ComplexGL C.L.n)⁻¹ =
      C.R.rationalMatrix (dualPointAction (pinningDatum d) (pinningStar d 1) x)
    simp
  twist := C.twist
  commute _ := Commute.one_right _
  finite := C.finite

private theorem coordinates_iff {B : Type} [Group B] [TopologicalSpace B]
    (a : B → dualCentre (pinningDatum d)) :
    CentreContinuous (pinningDatum d) a ↔ Continuous (fun b => C.torusMatrix (a b).val) :=
  (trivialChart C B).centreCoordinates.topology a

section Centre

variable {M : Type} [AddCommGroup M]
  {ρ : Representation ℤ Gal(AlgebraicClosure F/F) (pinningDatum d).Y}
  {τ : Representation ℤ Gal(AlgebraicClosure F/F) M}
  (f : IntertwiningMap ρ τ) (hf : Function.Surjective f)
  (hk : LinearMap.ker f.toLinearMap = (pinningDatum d).datum.corootSpan ℤ)

/-- Character descent and the closed torus embedding identify the analytic
character group with the centre equipped with its matrix topology. -/
private def centreEquiv :
    AnalyticDual τ ≃ₜ* Data.center C.L.toMatrixLGroup := by
  let D := pinningDatum d
  let r := MulEquiv.ofBijective (pull D f hk) (pull_bijective D f hf hk)
  let e := r.trans C.centreCoordinates.equiv
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply Continuous.subtype_mk
    apply (coordinates_iff C r).mp
    intro y
    exact (continuous_apply (f y.toAdd)).comp
      (show Continuous (AnalyticDual.coordinates τ) from continuous_induced_dom)
  · apply (continuous_induced_rng (f := AnalyticDual.coordinates τ)).mpr
    refine continuous_pi fun x => ?_
    obtain ⟨y, rfl⟩ := hf x
    have h : CentreContinuous D (fun z => r (e.symm z)) := by
      apply (coordinates_iff C _).mpr
      apply (continuous_subtype_val (p := (· ∈ Data.center C.L.toMatrixLGroup))).congr
      intro z
      exact congrArg Subtype.val (e.apply_symm_apply z).symm
    exact h (ofAdd y)

private def centreMap : AnalyticDual τ →ₜ* C.L.dual where
  toFun z := ⟨(centreEquiv C f hf hk z).val, (centreEquiv C f hf hk z).property.1⟩
  map_one' := Subtype.ext (congrArg
    (fun a : Data.center C.L.toMatrixLGroup => a.val) (map_one (centreEquiv C f hf hk)))
  map_mul' x y := Subtype.ext (congrArg
    (fun a : Data.center C.L.toMatrixLGroup => a.val) (map_mul (centreEquiv C f hf hk) x y))
  continuous_toFun := (continuous_subtype_val.comp (centreEquiv C f hf hk).continuous).subtype_mk _

private theorem centreMap_embedding : IsEmbedding (centreMap C f hf hk) := by
  apply IsEmbedding.of_comp (centreMap C f hf hk).continuous
    (continuous_subtype_val (p := (· ∈ C.L.dual)))
  exact (IsEmbedding.subtypeVal (p := (· ∈ Data.center C.L.toMatrixLGroup))).comp
    (centreEquiv C f hf hk).toHomeomorph.isEmbedding

private theorem centreMap_range :
    (centreMap C f hf hk).toMonoidHom.range = Subgroup.center C.L.dual := by
  ext x
  rw [Subgroup.mem_center_iff]
  constructor
  · rintro ⟨z, rfl⟩ g
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp
      (centreEquiv C f hf hk z).property.2 g.val g.property)
  · intro h
    have hx : x.val ∈ Data.center C.L.toMatrixLGroup :=
      ⟨x.property, Subgroup.mem_centralizer_iff.mpr fun g hg =>
        congrArg Subtype.val (h ⟨g,hg⟩)⟩
    obtain ⟨z, hz⟩ := (centreEquiv C f hf hk).surjective ⟨x.val,hx⟩
    exact ⟨z, Subtype.ext (congrArg (fun a : Data.center C.L.toMatrixLGroup => a.val) hz)⟩

end Centre

/-- The pinned splitting, with the second coordinate retained. -/
private def split : W →ₜ* C.L.group where
  toFun w := ⟨(C.σ w,w), (C.mem _ _).mpr (by
    rw [mul_inv_cancel]
    exact C.R.rationalMatrix.range.one_mem)⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) rfl)
  continuous_toFun := (C.continuous.prodMk continuous_id).subtype_mk _

private def extension : GroupExtension C.L.dual C.L.group W where
  inl := {
    toFun := C.L.includeDual
    map_one' := rfl
    map_mul' _ _ := by
      exact Subtype.ext (Prod.ext rfl (one_mul _).symm) }
  rightHom := (MonoidHom.snd _ _).comp C.L.group.subtype
  inl_injective := fun _ _ h => Subtype.ext (congrArg (fun g : C.L.group => g.val.1) h)
  range_inl_eq_ker_rightHom := by
    ext x
    change (∃ y, C.L.includeDual y = x) ↔ x.val.2 = 1
    constructor
    · rintro ⟨y,rfl⟩
      rfl
    · intro hx
      have h : (x.val.1, (1 : W)) = x.val := Prod.ext rfl hx.symm
      exact ⟨⟨x.val.1, show (x.val.1,(1 : W)) ∈ C.L.group by rw [h]; exact x.property⟩, Subtype.ext h⟩
  rightHom_surjective := fun w => ⟨split C w, rfl⟩

private theorem extension_exact [IsTopologicalGroup W] [T2Space W] :
    TopologicalGroup.IsSES (extension C).inl (extension C).rightHom := by
  have hp : Continuous (extension C).rightHom := continuous_subtype_val.snd
  have hi : Continuous (extension C).inl :=
    (continuous_subtype_val.prodMk (continuous_const (y := (1 : W)))).subtype_mk _
  refine ⟨⟨IsEmbedding.of_comp hi continuous_subtype_val.fst IsEmbedding.subtypeVal, ?_⟩,
    MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (IsQuotientMap.of_inverse (split C).continuous hp (fun _ => rfl)),
    MonoidHom.mulExact_iff.mpr (extension C).range_inl_eq_ker_rightHom.symm⟩
  change IsClosed ((extension C).inl.range : Set C.L.group)
  rw [(extension C).range_inl_eq_ker_rightHom]
  exact isClosed_eq hp continuous_const

end PinnedExtension

open PinnedExtension in
/-- The pinned matrix model supplies the ordinary topological extension and
its prescribed centre for all central twists. -/
theorem pinnedExtension : PinnedExtensionStatement := by
  intro F _ _ G hG
  let h := hG.isConnectedReductive
  have := h.isAffineHom
  have := h.smooth
  refine ⟨⟨geometricPinning h, (maximalTorusExistence F G).choose_spec.choose_spec⟩, ?_⟩
  intro d hd W _ _ _ _ q
  let K := AlgebraicClosure F
  let ρ := fundamentalGroupGalois F G K h
  let p := torusFundamentalMap F K d.torus hd.1 G h d.inclusion
  obtain ⟨hp, hk⟩ := maximalTorusQuotient torusFundamental F K d.torus hd.1 G h d.inclusion hd
  have hk' : LinearMap.ker p.toLinearMap = (pinningDatum d).datum.corootSpan ℤ :=
    hk d.rootDatum d.isRootDatum
  let T : Triplet d q := ⟨h, Iso.refl G, ⟨1, by decide, by rw [pinnedTwist.ordinary, pow_one]⟩, 1⟩
  obtain ⟨C, hc, _⟩ := matrixTriplet d q T
  let A : DualExtension ρ q (extension C) := {
    exact := extension_exact C
    splitting := split C
    proj_split := fun _ => rfl
    center := centreMap C p hp hk'
    embedding := centreMap_embedding C p hp hk'
    range_center := centreMap_range C p hp hk'
    action := by
      intro e z
      apply Subtype.ext
      apply Prod.ext
      · let r := pull (pinningDatum d) p hk'
        have he : weilCentreAction d q e.val.2 (r z) = r (q e.val.2 • z) :=
          Subtype.ext (pull_action (pinningDatum d) p hk' d.galoisAction (pinningStar d)
            d.exists_weyl_mul_galoisAction_eq_starAction (fun _ => rfl) (q e.val.2) z)
        change e.val.1 * C.torusMatrix (r z).val = C.torusMatrix (r (q e.val.2 • z)).val * e.val.1
        rw [← he, C.conjugate_center e.val e.property, inv_mul_cancel_right]
      · change e.val.2 * 1 = 1 * e.val.2
        rw [mul_one, one_mul] }
  exact ⟨C, hc, extension C, A, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun t => CoveredLGroup.law A t⟩

end Langlands.Endoscopy.Cover
