import Langlands.Endoscopy.Weighted.InducedCentralizerIso
import Langlands.Endoscopy.Weighted.HenselianFixedCosetTorus
import Langlands.Endoscopy.Weighted.ScalarOrdinaryClasses
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof

/-! # Ordinary class indices for the inducing row -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open GroupScheme.StarActionIndependence LocalDuality GeometricLie Multiplicative
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open Representation

namespace RootInduction
variable {D : BasedDatum} {Γ Δ : Type*} [Group Γ] [Group Δ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} (E : RootInduction ρ σ S M) (f : Δ →* Γ)
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Δ] {π : UnramifiedQuotient F Δ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π (σ.comp f) M} {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
  {X Y : ToralPoint D (SeparableClosure F)} {b : RegularParameter π (ρ.comp f) S}

local notation "K" => SeparableClosure F
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F K)
variable (B : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩)
   {Y₀ : B.AtPlace π e} (A : U.OrdinaryChart (E.localImage f b) X)
   (H : Y₀.U.OrdinaryChart (B.restrict.map b) (X.comp B.restrict.e.toLinearMap))

local notation "BG" => GroupScheme.baseChange (algebraBaseMap F K)

/-- Express the induced centralizer in terms of the original torus and its class map. -/
def inducedChart : Y₀.U.OrdinaryChart (B.restrict.map b) (X.comp B.restrict.e.toLinearMap) where
  hx := H.hx
  T := A.T
  j := CommGroupScheme.groupHom (E.centralizerIso f B A H).hom ≫ H.j
  hj := SubgroupFunctor.IsRepresentedBy.iso_hom_comp
    (TransferFactor.ConjugatingIsoRoots.groupIso (E.centralizerIso f B A H)) H.hj
  hm := IsMaximalTorus.iso_comp (T' := A.T)
    (TransferFactor.ConjugatingIsoRoots.groupIso (E.centralizerIso f B A H)) H.hm
  g := H.g
  z := H.z
  hz := H.hz
  hg := H.hg
  c := (BC).mapIso (E.centralizerIso f B A H) ≪≫ H.c
  conj := by
    let t := CommGroupScheme.groupHom (E.centralizerIso f B A H).hom
    change ((BG).map t ≫ CommGroupScheme.groupHom H.c.hom) ≫ (BG).map Y₀.C.P.inclusion =
      (BG).map (t ≫ H.j) ≫ _
    rw [Category.assoc, Functor.map_comp, Category.assoc]
    exact congrArg ((BG).map t ≫ ·) H.conj
  d := A.d
  hd := A.hd

local notation "R" => E.inducedChart f B A H

theorem inducedChart_character (x : B.H.X) :
    (R).characters x = A.characters (B.restrict.e x) := by
  change ((BC).map (E.centralizerIso f B A H).hom ≫ H.c.hom) ≫ Y₀.C.L.weight x = _
  rw [Category.assoc]
  exact E.centralizerIso_character f B A H x

theorem inducedChart_coroot (i : B.H.I) :
    (R).cocharacters (B.H.datum.coroot i) = A.cocharacters (D.datum.coroot (B.index i)) := by
  apply A.datum.flip.toPerfPair.injective
  refine LinearMap.ext fun χ => ?_
  obtain ⟨x, rfl⟩ := A.characters.surjective χ
  obtain ⟨z, rfl⟩ := B.restrict.e.surjective x
  change A.datum.toLinearMap (A.characters (B.restrict.e z)) _ = A.datum.toLinearMap _ _
  rw [A.geometric.1, A.pairing, ← E.inducedChart_character, ← B.pairing]
  exact (R).pairing z _

/-- Every induced class has a lift to the span of the inducing coroots in the original lattice. -/
theorem inducedChart_lift (c : (Y₀.U.family.data (B.restrict.map b)).C) :
    ∃ y ∈ Submodule.span ℤ (D.datum.coroot '' S),
      Coinvariants.mk (torusAction F K A.T) (A.cocharacters y) = (R).index c := by
  let g : B.H.Y ≃ₗ[ℤ] D.Y := (R).cocharacters.trans A.cocharacters.symm
  obtain ⟨z, hz, hc⟩ := ((R).ordinary_index Y₀.normalized.levi).exists_lift c
  refine ⟨g z, ?_, ?_⟩
  · change z ∈ (Submodule.span ℤ (D.datum.coroot '' S)).comap g.toLinearMap
    refine (Submodule.span_le.mpr ?_) hz
    rintro _ ⟨i, _, rfl⟩
    change A.cocharacters.symm ((R).cocharacters (B.H.datum.coroot i)) ∈
      Submodule.span ℤ (D.datum.coroot '' S)
    rw [E.inducedChart_coroot, LinearEquiv.symm_apply_apply]
    exact Submodule.subset_span (Set.mem_image_of_mem _ (B.index i).property)
  · change Coinvariants.mk (torusAction F K A.T)
      (A.cocharacters (A.cocharacters.symm ((R).cocharacters z))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hc

/-- The induced index occurs exactly once in the original set of rational classes. -/
theorem inducedChart_match (h : U.Normalized) (c : (Y₀.U.family.data (B.restrict.map b)).C) :
    ∃! a, A.index a = (R).index c := by
  obtain ⟨y, hy, hc⟩ := E.inducedChart_lift f B A H c
  have ht := ((((R).ordinary_index Y₀.normalized.levi).2 _).mp ⟨c, rfl⟩).1
  have hy' : y ∈ Submodule.span ℤ (D.datum.coroot '' M) :=
    Submodule.span_mono (Set.image_mono (fun i hi => ((E.roots i).mp hi).1)) hy
  obtain ⟨a, ha⟩ := ((A.ordinary_index h.levi).2 _).mpr ⟨ht, y, hy', hc⟩
  exact ⟨a, ha, fun a' ha' => (A.ordinary_index h.levi).1 (ha'.trans ha.symm)⟩

/-- On matching classes the original endoscopic class weight is one. -/
theorem local_character_of_inducedChart (hx : toralOrbit S X = b.val)
    {a : (U.family.data (E.localImage f b)).C} {c : (Y₀.U.family.data (B.restrict.map b)).C}
    (ha : A.index a = (R).index c) : (E.local_character f U b).choose a = 1 := by
  obtain ⟨y, hy, hc⟩ := E.inducedChart_lift f B A H c
  have he : E.κ (ofAdd y) = 1 := by
    clear hc
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨i, hi, rfl⟩ := h
      exact ((E.roots i).mp hi).2
    | zero => rw [ofAdd_zero, map_one]
    | add _ _ _ _ hu hv => rw [ofAdd_add, map_mul, hu, hv, mul_one]
    | smul _ _ _ hu => rw [ofAdd_zsmul, map_zpow, hu, one_zpow]
  obtain ⟨κ, hw, hk⟩ := ((E.local_character f U b).choose_spec X hx).2 A
  rw [hw]
  refine (classWeight_of_lift (F := F) («K» := K) (T := A.T) (M := C.M) (x := U.y (E.localImage f b))
    (j := A.j) (hj := A.hj) (A := (U.orbit (E.localImage f b)).A) (d := A.d) κ⁻¹ a
    (A.cocharacters y) (hc.trans ha.symm)).trans ((hk y).trans ?_)
  change ((E.κ (ofAdd y))⁻¹ : ℂˣ).val = 1
  rw [he, inv_one, Units.val_one]

end RootInduction
end Langlands.Endoscopy.Weighted
