import Langlands.Endoscopy.TorusLLC.PadicOrdinary
import Langlands.Endoscopy.TorusLLC.GeometricFactorTower
import Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof

/-! # Transfer of geometric units and comparison over p-adic towers -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open LocalClassField LocalClassField.CommonClosure Weil.Local GroupExtensionPushout
open GroupExtensionPushout.Section TorusPointsTensorGalois FiniteSplitting
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 2500
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

local notation "K" => F.Carrier
local notation "Ω" => AlgebraicClosure F.Carrier
local notation "πW" => nonarchProjection F.Carrier

variable (E L : FiniteIntermediateExtension F.Carrier)

/-- Local reciprocity followed by inclusion in the geometric units. -/
def padicGeometricUnits : weilSubgroup πW E.field →* Ωˣ :=
  (Units.map (algebraMap E.field Ω).toMonoidHom).comp (padicReciprocity F E.field)

lemma padicGeometricUnits_transfer (h : E.field ≤ L.field)
    (H : Subgroup (localWeilGroup F)) (hH : H = weilSubgroup πW E.field)
    (U : Subgroup H) [U.FiniteIndex] (hU : U = (weilSubgroup πW L.field).subgroupOf H)
    (f : U →* Ωˣ) (hf : ∀ (x : U) (hx : x.val.val ∈ weilSubgroup πW L.field),
      f x = padicGeometricUnits F L ⟨x.val.val, hx⟩) (w : H) :
    MonoidHom.transfer f w = padicGeometricUnits F E
      ⟨w.val, show w.val ∈ weilSubgroup πW E.field from hH ▸ w.property⟩ := by
  subst H
  subst U
  let HE := weilSubgroup πW E.field
  let HL := weilSubgroup πW L.field
  have hW : HL ≤ HE := Subgroup.comap_mono (IntermediateField.fixingSubgroup_antitone h)
  let P := HL.subgroupOf HE
  let e := constructedReciprocityFamily F
  let inc := Units.map (algebraMap L.field Ω).toMonoidHom
  let ρ : P →ₜ* HL := subgroupOfEquiv hW
  let g := (e L).toMonoidHom.comp (abelianizationMap ρ).toMonoidHom
  have eq : f = (inc.comp g).comp (abelianizationProjection P).toMonoidHom := by
    exact MonoidHom.ext fun x => hf x x.property
  rw [eq, GroupTheory.Transfer.transfer_comp]
  have hn := constructedReciprocityFamily_normalized_of_geometricComparison F
    ClassFieldTheory.Local.finiteGeometricCupArtinCharacterComparison F.canonicalTopologicalData
  have ht := DFunLike.congr_fun (hn.1.2.1 E L h) (abelianizationProjection HE w)
  exact congrArg inc ht

variable [IsGalois F.Carrier E.field] [IsGalois F.Carrier L.field]
    (T : CommGroupScheme (Spec (CommRingCat.of F.Carrier))) [IsAffine T.X.left]
    (hs : IsSplitTorus (baseChanged F.Carrier E.field T).toGrp)
    (hl : IsSplitTorus (baseChanged F.Carrier L.field T).toGrp)
local notation "Q" => padicQuotient F L
local notation "ρ" => torusAction K Ω T

omit [IsGalois F.Carrier E.field] in
private lemma padic_tower_aux (h : E.field ≤ L.field)
    (d : Gal(L.field/K) →* Gal(E.field/K)) (q : localWeilGroup F →* Gal(E.field/K))
    (he : q = d.comp Q) (hq : ∀ (w : localWeilGroup F) (x : E.field),
      πW w (algebraMap E.field Ω x) = algebraMap E.field Ω (q w x))
    (hk : q.ker = weilSubgroup πW E.field) (s : Section q) (t : Section Q)
    (u : q.ker →* E.fieldˣ)
    (hu : ∀ (n : q.ker) (hn : n.val ∈ weilSubgroup πW E.field),
      geometricUnits K E.field u n = padicGeometricUnits F E ⟨n.val, hn⟩)
    {z : ordinaryCocycles ρ πW} {χ ψ : TorusPoints K T →* ℂˣ}
    (hz : Matches K E.field T hs πW s u z χ)
    (hz' : Matches K L.field T hl πW t (padicKernelMap F L) z ψ) : χ = ψ := by
  subst q
  let b := Section.ofSurjective (innerQuotient_surjective Q d (padicQuotient_surjective F L))
  refine Matches.tower K E.field T hs πW L.field hl Q d (padicQuotient_compatible F L)
    hq s b u (padicKernelMap F L) ?_ t hz hz'
  intro n
  have hU : (innerQuotient Q d).ker = (weilSubgroup πW L.field).subgroupOf (d.comp Q).ker := by
    rw [← padicQuotient_ker F L]
    ext w
    exact ⟨fun hw => congrArg Subtype.val (MonoidHom.mem_ker.mp hw),
      fun hw => Subtype.ext (show Q w.val = 1 from hw)⟩
  exact (padicGeometricUnits_transfer F E L h _ hk _ hU _ (fun _ _ => rfl) n).trans
    (hu n _).symm

theorem padic_matches_tower (h : E.field ≤ L.field)
    (s : Section (padicQuotient F E)) (t : Section Q)
    {z : ordinaryCocycles ρ πW} {χ ψ : TorusPoints K T →* ℂˣ}
    (hz : Matches K E.field T hs πW s (padicKernelMap F E) z χ)
    (hz' : Matches K L.field T hl πW t (padicKernelMap F L) z ψ) : χ = ψ := by
  let : Algebra E.field L.field := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower K E.field L.field := IsScalarTower.of_algebraMap_eq' rfl
  let d : Gal(L.field/K) →* Gal(E.field/K) := AlgEquiv.restrictNormalHom E.field
  have he : padicQuotient F E = d.comp Q := by
    ext w x
    exact (padicQuotient_compatible F E w x).symm.trans
      ((padicQuotient_compatible F L w (algebraMap E.field L.field x)).trans
        (congrArg L.field.val (AlgEquiv.restrictNormal_commutes (Q w) E.field x).symm))
  exact padic_tower_aux F E L T hs hl h d _ he (padicQuotient_compatible F E)
    (padicQuotient_ker F E) s t _ (fun _ _ => rfl) hz hz'

end Langlands.Endoscopy.TorusLLC
