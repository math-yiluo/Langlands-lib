import Langlands.Endoscopy.TorusLLC.PadicTate
import Langlands.Endoscopy.TorusLLC.FiniteNormTopology

/-! # The ordinary correspondence over a p-adic splitting field -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover
open LocalClassField LocalClassField.CommonClosure Weil.Local GroupExtensionPushout
open TorusPointsTensorGalois FiniteSplitting LocalDuality
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 2500

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable (E : FiniteIntermediateExtension F.Carrier) [IsGalois F.Carrier E.field]

local notation "K" => F.Carrier
local notation "Ω" => AlgebraicClosure F.Carrier
local notation "πW" => nonarchProjection F.Carrier
local notation "q" => padicQuotient F E
local notation "N" => weilSubgroup (nonarchProjection F.Carrier) E.field

lemma padicQuotient_compatible (w : localWeilGroup F) (x : E.field) :
    πW w (algebraMap E.field Ω x) = algebraMap E.field Ω (q w x) :=
  (AlgEquiv.restrictNormal_commutes (πW w) E.field x).symm

lemma padicQuotient_ker : (q).ker = N := by
  ext w
  constructor
  · intro hw
    exact (padicKernelInclusion F E ⟨w, hw⟩).property
  · intro hw
    obtain ⟨n, hn⟩ := padicKernelInclusion_surjective F E ⟨w, hw⟩
    have e : n.val = w := congrArg Subtype.val hn
    rw [← e]
    exact n.property

lemma padicQuotient_open : IsOpen ((q).ker : Set (localWeilGroup F)) := by
  rw [padicQuotient_ker]
  exact E.field.fixingSubgroup_isOpen.preimage (πW).continuous

/-- The kernel of the finite quotient identified with the fixing Weil subgroup. -/
def padicKernelEquiv : (q).ker ≃ₜ* N := by
  let inv : N → (q).ker := fun w =>
    ⟨w.val, show w.val ∈ (q).ker by rw [padicQuotient_ker]; exact w.property⟩
  exact {
    toFun := padicKernelInclusion F E
    invFun := inv
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := map_mul (padicKernelInclusion F E)
    continuous_toFun := continuous_subtype_val.subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ }

private local instance : TopologicalSpace E.field := (canonicalData F E).topology
private local instance : ValuativeRel E.field := (canonicalData F E).valuativeRel
private local instance : IsNonarchimedeanLocalField E.field := (canonicalData F E).localField

theorem padicKernelMap_quotient : _root_.Topology.IsQuotientMap (padicKernelMap F E) := by
  have h : _root_.Topology.IsQuotientMap (abelianizationProjection N) :=
    QuotientGroup.isQuotientMap_mk (commutator N).topologicalClosure
  exact (constructedReciprocityFamily F E).toHomeomorph.isQuotientMap.comp
    (h.comp (padicKernelEquiv F E).toHomeomorph.isQuotientMap)

variable (T : CommGroupScheme (Spec (CommRingCat.of F.Carrier)))
    (hs : IsSplitTorus (baseChanged F.Carrier E.field T).toGrp)
local notation "ρ" => torusAction K Ω T

include hs in
lemma padicKernelMap_trivial (z : ordinaryCocycles ρ πW) (n : (q).ker)
    (hn : padicKernelMap F E n = 1) : z.val n.val = 1 := by
  have hmul (x y : N) : z.val (x.val * y.val) = z.val x * z.val y := by
    have hx : x.val ∈ (q).ker := by rw [padicQuotient_ker]; exact x.property
    rw [z.property, smul_kernel K E.field T hs πW q (padicQuotient_compatible F E) ⟨x.val, hx⟩]
  have e : abelianizationProjection N (padicKernelInclusion F E n) = 1 := by
    apply (constructedReciprocityFamily F E).injective
    rw [map_one]
    exact hn
  apply coord_ext K E.field T hs
  intro ν
  let f : N →ₜ* ℂˣ :=
    ⟨MonoidHom.mk' (fun x : N => coord K E.field T (z.val x.val) ν)
      (fun x y => by rw [Subgroup.coe_mul, hmul, coord_mul]),
      (continuous_coord K E.field T ν).comp (z.val.continuous.comp continuous_subtype_val)⟩
  change abelianizationLift f (abelianizationProjection N (padicKernelInclusion F E n)) = 1
  rw [e, map_one]

set_option maxHeartbeats 1000000 in
include hs in
theorem exists_padicOrdinary [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom]
    (s : Section q) :
    ∃ L : ordinaryCocycles ρ πW →* (TorusPoints K T →ₜ* ℂˣ),
      IsOrdinaryTorusLLC ρ πW L ∧ ∀ z,
        Matches K E.field T hs πW s (padicKernelMap F E) z (L z).toMonoidHom := by
  let : Algebra (Padic p) E.field := (E.asPadicField (p := p)).algebra
  let : IsScalarTower (Padic p) K E.field := IsScalarTower.of_algebraMap_eq' rfl
  have : IsModuleTopology K E.field :=
    PadicField.padicTowerModuleTopology p F (E.asPadicField (p := p))
  exact exists_ordinary K E.field T hs πW (padicQuotient_compatible F E) s (padicKernelMap F E)
    (padicKernelMap_conj F E) (padicQuotient_open F E)
    (continuous_iff_normProbe K E.field T hs _ (padicKernelMap_quotient F E))
    (padicKernelMap_surjective F E) (padicKernelMap_isTateClass F E s)
    (padicKernelMap_trivial F E T hs)

end Langlands.Endoscopy.TorusLLC
