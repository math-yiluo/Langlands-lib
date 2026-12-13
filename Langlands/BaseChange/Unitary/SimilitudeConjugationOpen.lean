import Langlands.BaseChange.Unitary.SimilitudeRigidTwist
import Langlands.BaseChange.Unitary.SimilitudeFixedSubmersion
import Langlands.BaseChange.Unitary.SimilitudeBoxOpenness
import Langlands.BaseChange.Unitary.SimilitudePowerOpen
import Langlands.BaseChange.Unitary.SimilitudeCentralizerUnimodular

/-! # Local openness for stable regular fibres -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory Filter Topology
open Langlands.Aubert.General Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

section Topology

variable {X Y : Type} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]

theorem SimilitudeFixedOpen.of_equiv {φ : X →* X} {ψ : Y →* Y} (e : X ≃ₜ* Y)
    (he : ∀ a, e (φ a) = ψ (e a)) (h : SimilitudeFixedOpen ψ) : SimilitudeFixedOpen φ := by
  intro U hu V hv
  have ht : Tendsto e.symm (𝓝 1) (𝓝 1) := by
    rw [← map_one e.symm]
    exact e.symm.continuous.tendsto 1
  have ht' : Tendsto e (𝓝 1) (𝓝 1) := by
    rw [← map_one e]
    exact e.continuous.tendsto 1
  filter_upwards [ht' (h _ (ht hu) _ (ht hv))] with x hx
  obtain ⟨a, ha, b, hb, hf, heq⟩ := hx
  refine ⟨e.symm a, ha, e.symm b, hb, e.injective ?_, e.injective ?_⟩
  · rw [he, e.apply_symm_apply, hf]
  · rw [map_mul, map_mul, map_inv, he, e.apply_symm_apply, e.apply_symm_apply, heq]

theorem similitudeConjugationOpen_of_fixed [IsTopologicalGroup X] {θ : X →* X} {u : X}
    (h : SimilitudeFixedOpen ((MulAut.conj u).toMonoidHom.comp θ)) :
    SimilitudeConjugationOpen θ u := by
  intro K hk B hb
  rw [nhds_subtype] at hb
  obtain ⟨V, hv, hV⟩ := mem_comap.mp hb
  have ht : Tendsto (fun z => z * u⁻¹) (𝓝 u) (𝓝 1) := by
    rw [← mul_inv_cancel u]
    exact (continuous_id.mul (continuous_const (y := u⁻¹))).tendsto u
  filter_upwards [ht (h K hk V hv)] with x hx
  obtain ⟨a, ha, b, hb, hf, he⟩ := hx
  change u * θ b * u⁻¹ = b at hf
  have hmem : b ∈ twistedCentralizer θ u := by
    rw [mem_twistedCentralizer, mul_assoc, mul_inv_eq_iff_eq_mul.mp hf, inv_mul_cancel_left]
  refine ⟨b * u, @hV ⟨b, hmem⟩ hb, a, ha, ?_⟩
  change a⁻¹ * b * (u * θ a * u⁻¹) = x * u⁻¹ at he
  simpa only [twistedConj_apply, mul_assoc, inv_mul_cancel, mul_one] using congrArg (· * u) he

end Topology

variable {k F : Type} [Field k] [fF : NontriviallyNormedField F] [Algebra k F]

private local instance (priority := high) : TopologicalSpace F :=
  fF.toNormedField.toUniformSpace.toTopologicalSpace

private local instance (priority := high) : IsTopologicalRing F :=
  NonUnitalSeminormedRing.toIsTopologicalRing

variable [CompleteSpace F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "s" => Spec.algebraMap k F
local notation "G₀" => (GroupScheme.baseChange s).obj G
local notation "P" => CommAlgCat.of k F
local notation "P₀" => CommAlgCat.of F F

private local instance : IsAffineHom (G₀).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom s)
  infer_instance

private local instance : IsAffine (G₀).X.left := isAffine_of_isAffineHom (G₀).X.hom

private local instance : LocallyOfFiniteType (G₀).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom s)
  infer_instance

private local instance (R : Type) [CommRing R] [Algebra R F] :
    TopologicalSpace (CommAlgCat.of R F) := inferInstanceAs (TopologicalSpace F)
private local instance (R : Type) [CommRing R] [Algebra R F] :
    IsTopologicalRing (CommAlgCat.of R F) := inferInstanceAs (IsTopologicalRing F)
private local instance (R : Type) [CommRing R] [Algebra R F] :
    T2Space (CommAlgCat.of R F) := inferInstanceAs (T2Space F)
local instance conjugationPointsTopology : TopologicalSpace (G.affinePoints P) := G.affinePointsTopologicalSpace P
local instance conjugationPointsGroup : IsTopologicalGroup (G.affinePoints P) := G.affinePointsIsTopologicalGroup P
local instance conjugationChangedTopology : TopologicalSpace ((G₀).affinePoints P₀) := (G₀).affinePointsTopologicalSpace P₀
local instance conjugationChangedGroup : IsTopologicalGroup ((G₀).affinePoints P₀) :=
  (G₀).affinePointsIsTopologicalGroup P₀
local notation "E" => affinePointsBaseChangeContinuousMulEquiv k F F G
local notation "Q" => CommAlgCat.of k (DualNumber F)
local notation "Q₀" => CommAlgCat.of F (DualNumber F)

/-- The submersion at one for the automorphism obtained by composing the twist
with inner conjugation yields the required neighbourhood of the fibre point. -/
theorem similitudeConjugationOpen_of_rigid (f : G ≅ G) (u : G.affinePoints P)
    (hr : SimilitudeRigidAction (Lie.reduction G (A := F))
      ((MulAut.conj (Lie.constant G u)).toMonoidHom.comp (G.affinePointsTarget f.hom Q))) :
    SimilitudeConjugationOpen (G.affinePointsTarget f.hom P) u := by
  let f₀ := (GroupScheme.baseChange s).mapIso f
  let b := (AffineWeil.sectionsCoeffEquiv F G₀).symm (E u)
  have hb : (G₀).constantPoint b ((algSpec (CommRingCat.of F)).obj (Opposite.op P₀)) = E u :=
    (constantPoint_selfCoefficient b).trans ((AffineWeil.sectionsCoeffEquiv F G₀).apply_symm_apply _)
  let ψ := f₀.trans ((G₀).innerIso b)
  apply similitudeConjugationOpen_of_fixed
  apply SimilitudeFixedOpen.of_equiv (ψ := (G₀).affinePointsTarget ψ.hom P₀) E
  · intro a
    change E (u * G.affinePointsTarget f.hom P a * u⁻¹) =
      E a ≫ (f₀.hom ≫ ((G₀).innerIso b).hom).hom.hom
    rw [map_mul, map_mul, map_inv, Grp.comp_hom_hom, ← Category.assoc,
      (G₀).comp_innerIso_hom, hb]
    exact congrArg (fun z => E u * z * (E u)⁻¹) (affinePointBaseChange_target f a)
  apply similitudeFixedOpen_of_tangent ψ
  let e := Lie.affineBaseChangeEquiv k F G (DualNumber F)
  have hψ : SimilitudeRigidAction (Lie.reduction G₀ (A := F))
      ((G₀).affinePointsTarget ψ.hom Q₀) := by
    apply hr.of_injective e.toMonoidHom e.injective
    · intro a ha
      exact (Lie.affineBaseChangeEquiv_reduction k F G a).symm.trans (by rw [ha, map_one])
    intro a
    have hc : (G₀).constantPoint b ((algSpec (CommRingCat.of F)).obj (Opposite.op Q₀)) =
        Lie.constant G₀ (E u) := by
      rw [← hb]
      exact ((G₀).constantPoint_naturality b ((algSpec (CommRingCat.of F)).map
        (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom F F F)).op)).symm
    change e (a ≫ (f₀.hom ≫ ((G₀).innerIso b).hom).hom.hom) =
      Lie.constant G u * G.affinePointsTarget f.hom Q (e a) * (Lie.constant G u)⁻¹
    rw [Grp.comp_hom_hom, ← Category.assoc, (G₀).comp_innerIso_hom, hc, map_mul, map_mul, map_inv]
    have he : e (Lie.constant G₀ (E u)) = Lie.constant G u :=
      (Lie.affineBaseChangeEquiv_constant k F G (E u)).trans
        (congrArg (Lie.constant G) (affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv k F F G u))
    rw [he]
    exact congrArg (fun z => Lie.constant G u * z * (Lie.constant G u)⁻¹)
      (Lie.affineBaseChangeEquiv_target k F f.hom a)
  exact fun x => hψ x.val x.property

/-- Power maps admit an open injective restriction at one in a centralizer. -/
theorem similitudePowerOpen_centralizer (g : G.affinePoints P) (d : ℕ) (hd : 0 < d) :
    SimilitudePowerOpen (twistedCentralizer (MonoidHom.id _) g) d := by
  have h := SimilitudePowerOpen.of_equiv E (similitudePowerOpen_of_smooth G₀
    (affineCartierSmooth F G₀ inferInstance inferInstance) d hd)
  apply h.fixed (MulAut.conj g).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const)
  intro x
  rw [mem_twistedCentralizer]
  change x⁻¹ * g * x = g ↔ g * x * g⁻¹ = x
  rw [mul_inv_eq_iff_eq_mul, mul_assoc (x⁻¹), inv_mul_eq_iff_eq_mul]

end Langlands.BaseChange.Unitary
