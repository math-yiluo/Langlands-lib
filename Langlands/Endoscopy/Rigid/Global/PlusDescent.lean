import Langlands.Endoscopy.Rigid.Global.FundamentalSquare
import Langlands.Endoscopy.Rigid.ReductiveQuotientProof
import Langlands.Endoscopy.Rigid.RefinedCenter
import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralIsogeny

/-! # Descent of a prescribed dual torus point to the plus center -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.PlusDescent

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Projection from any chosen maximal torus to the default presentation. -/
def project (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K]
    (hG : IsConnectedReductive G) (t : Choice F G) :
    t.lattice K →ₗ[ℤ] fundamentalGroup F G K hG :=
  (changePresentation K t (chosenChoice F G hG)).toLinearMap.comp (t.projection K)

theorem project_surjective (hG : IsConnectedReductive G) (t : Choice F G) :
    Function.Surjective (project K hG t) :=
  (changePresentation K t (chosenChoice F G hG)).surjective.comp (t.corootImage K).mkQ_surjective

theorem project_zero_iff (hG : IsConnectedReductive G) (t : Choice F G) (x : t.lattice K) :
    project K hG t x = 0 ↔ x ∈ t.corootImage K := by
  let e := changePresentation K t (chosenChoice F G hG)
  change e (t.projection K x) = 0 ↔ _
  rw [← e.map_zero, e.injective.eq_iff]
  exact Submodule.Quotient.mk_eq_zero _

variable {X : ReductiveObject F} (h : X.IsValid K) (a : CompatibleChoices X.q)

local notation "qπ" => fundamentalGroupMap F K X.G X.Gbar h.reductive h.reductive_bar X.q
local notation "P" => project K h.reductive a.source
local notation "Q" => project K h.reductive_bar a.target

theorem project_map (x : a.source.lattice K) :
    Q (latticeMap a.torusMap x) = qπ (P x) := by
  unfold project
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, fundamentalGroupMap]
  rw [← mapTo_factor K a.source a.target X.q a.torusMap a.comm, changePresentation_map]

/-- The projection used in the refined center, in quotient torus coordinates. -/
def plusProject : a.target.lattice K →ₗ[ℤ] YbarPlusRed h :=
  (augmentationImageRed h).mkQ.comp Q

theorem plusProject_surjective : Function.Surjective (plusProject h a) :=
  (augmentationImageRed h).mkQ_surjective.comp (project_surjective _ _)

theorem plusProject_map (x : a.source.lattice K) :
    plusProject h a (latticeMap a.torusMap x) = toYbarPlusRed h (P x) := by
  rw [plusProject, LinearMap.comp_apply, project_map h a]
  rfl

variable [CharZero F]

include h in
/-- The whole target coroot image comes from the source coroot image for a
finite central quotient. -/
theorem lift_coroot (x : a.target.lattice K) (hx : x ∈ a.target.corootImage K) :
    ∃ z ∈ a.source.corootImage K, latticeMap a.torusMap z = x := by
  let B := CommGroupScheme.baseChange (algebraBaseMap F K)
  have hp := h.isCentralIsogeny
  let Z : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { kernel X.q with comm := hp.isCentral_kernelι.isCommMonObj }
  have hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι X.q)) X.q :=
    ⟨hp.flat, hp.surjective, hp.locallyOfFinitePresentation, rfl⟩
  obtain ⟨ψ, hψ⟩ := CentralTorus.exists_coverIso (Z := Z) (i := kernelι X.q)
    (b := a.source) (c := a.target) h.reductive h.reductive_bar hq hp.isCentral_kernelι
  obtain ⟨φ, hφ⟩ := CentralTorus.exists_scTorusIso ψ hψ a.comm
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := (cocharacterLattice.congr (B.mapIso φ)).surjective t
  refine ⟨_, ⟨s, rfl⟩, ?_⟩
  change (s ≫ B.map a.source.scToTorus) ≫ B.map a.torusMap =
    (s ≫ B.map φ.hom) ≫ B.map a.target.scToTorus
  rw [Category.assoc, Category.assoc, ← _root_.CategoryTheory.Functor.map_comp,
    ← _root_.CategoryTheory.Functor.map_comp, hφ]

variable (χ : ReductiveCenterDual h) (t : Multiplicative (a.target.lattice K) →* ℂˣ)
  (ht : ∀ x : a.source.lattice K, t (ofAdd (latticeMap a.torusMap x)) =
    χ (ofAdd (project K h.reductive a.source x)))

include ht in
theorem exists_center :
    ∃ d : fundamentalGroup F X.Gbar K h.reductive_bar →ₗ[ℤ] Additive ℂˣ,
      (∀ x, d (Q x) = Additive.ofMul (t (ofAdd x))) ∧
      ∀ m, d (qπ m) = Additive.ofMul (χ (ofAdd m)) := by
  let l := (MonoidHom.toAdditiveRight t).toIntLinearMap
  have hk : a.target.corootImage K ≤ LinearMap.ker l := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := lift_coroot h a x hx
    change Additive.ofMul (t (ofAdd (latticeMap a.torusMap z))) = 0
    rw [ht, (project_zero_iff _ _ _).mpr hz, ofAdd_zero, map_one]
    rfl
  let e := changePresentation K a.target (chosenChoice F X.Gbar h.reductive_bar)
  let d := ((a.target.corootImage K).liftQ l hk).comp e.symm.toLinearMap
  have hd (x : a.target.lattice K) : d (Q x) = Additive.ofMul (t (ofAdd x)) := by
    change (a.target.corootImage K).liftQ l hk (e.symm (e (a.target.projection K x))) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨d, hd, fun m => ?_⟩
  obtain ⟨x, rfl⟩ := project_surjective h.reductive a.source m
  rw [← project_map h a, hd, ht]

include ht in
/-- A specified lift on the quotient torus determines a unique refined
central element when its restriction is a Galois-fixed central element. -/
theorem existsUnique_plus (hχ : IsGaloisFixedCenter χ) :
    ∃! s : ReductiveDualPlus h, centerImage s = χ ∧
      ∀ x, s (ofAdd (plusProject h a x)) = t (ofAdd x) := by
  obtain ⟨d, hd, hdq⟩ := exists_center h a χ t ht
  have hg := (algebraicFundamentalGroupMap F K X.G X.Gbar h.reductive h.reductive_bar
    (chosenChoice F X.G h.reductive) (chosenChoice F X.Gbar h.reductive_bar) X.q).2.2.1
  have hk : augmentationImageRed h ≤ LinearMap.ker d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, m, rfl⟩
    have he : qπ (fundamentalGroupGalois F X.G K h.reductive σ m) =
        fundamentalGroupGalois F X.Gbar K h.reductive_bar σ (qπ m) := hg σ m
    change d (fundamentalGroupGalois F X.Gbar K h.reductive_bar σ (qπ m) - qπ m) = 0
    rw [map_sub, ← he, hdq, hdq, hχ σ m, sub_self]
  let s : ReductiveDualPlus h :=
    MonoidHom.toAdditiveRight.symm ((augmentationImageRed h).liftQ d hk).toAddMonoidHom
  have hs (x) : s (ofAdd (plusProject h a x)) = t (ofAdd x) :=
    congrArg Additive.toMul (hd x)
  refine ⟨s, ⟨MonoidHom.ext fun m => congrArg Additive.toMul (hdq m.toAdd), hs⟩, ?_⟩
  intro s' hs'
  apply MonoidHom.ext
  intro m
  obtain ⟨x, hx⟩ := plusProject_surjective h a m.toAdd
  change s' (ofAdd m.toAdd) = s (ofAdd m.toAdd)
  rw [← hx, hs'.2, hs]

end Langlands.Endoscopy.Rigid.Global.PlusDescent
