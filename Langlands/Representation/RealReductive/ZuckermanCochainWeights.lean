import Langlands.Representation.Archimedean.ExteriorPowerDerivation
import Langlands.Representation.Archimedean.RelativeCohomologyTangent
import Langlands.Algebra.HarishChandra.CartanModuleWeights
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Batteries.Tactic.OpenPrivate

/-! # Weight coordinates on relative cochains -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Langlands.Algebra.HarishChandra
open private alternating_comp_section_eq from
  Langlands.Representation.Archimedean.RelativeCohomologyTangent

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V I : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (s : LieSubalgebra ℂ L) (q : ℕ)

local notation "Q" => L ⧸ s.toSubmodule
local notation "W" => ⋀[ℂ]^q (Q)

/-- The infinitesimal action of the subalgebra on the quotient by itself. -/
def quotientAd (X : s) : Module.End ℂ (Q) :=
  s.toSubmodule.mapQ s.toSubmodule (LieAlgebra.ad ℂ L (X : L))
    (fun _ hy => s.lie_mem X.property hy)

@[simp] theorem quotientAd_mkQ (X : s) (x : L) :
    quotientAd s X (s.toSubmodule.mkQ x) = s.toSubmodule.mkQ ⁅(X : L), x⁆ := rfl

/-- The wedge of the images of a tuple in the quotient. -/
def quotientWedge : L [⋀^Fin q]→ₗ[ℂ] (W) :=
  (exteriorPower.ιMulti ℂ q).compLinearMap s.toSubmodule.mkQ

theorem quotientWedge_ext {F G : (W) →ₗ[ℂ] V}
    (h : ∀ x, F (quotientWedge s q x) = G (quotientWedge s q x)) : F = G := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Function.Surjective.piMap (fun _ : Fin q => s.toSubmodule.mkQ_surjective) z
  exact h x

theorem quotientWedge_lie (X : s) (x : Fin q → L) :
    exteriorPowerDerivation q (quotientAd s X) (quotientWedge s q x) =
      ∑ i, quotientWedge s q (Function.update x i ⁅(X : L), x i⁆) := by
  let p := s.toSubmodule.mkQ
  change exteriorPowerDerivation q (quotientAd s X) (exteriorPower.ιMulti ℂ q (fun i => p (x i))) = _
  rw [exteriorPowerDerivation_apply_ιMulti]
  refine Finset.sum_congr rfl fun i _ => congrArg (exteriorPower.ιMulti ℂ q) ?_
  funext j
  by_cases h : j = i
  · subst j
    simp [p]
    rfl
  · simp [Function.update_of_ne h, p]

theorem relativeCochains_iff_equivariant (F : (W) →ₗ[ℂ] V) :
    F.compAlternatingMap (quotientWedge s q) ∈ relativeCochains π s q ↔
      ∀ X : s, (π (X : L)).comp F = F.comp (exteriorPowerDerivation q (quotientAd s X)) := by
  constructor
  · intro hf X
    apply quotientWedge_ext s q
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, quotientWedge_lie, map_sum]
    exact hf.2 X X.property x
  · intro h
    constructor
    · intro x i hi
      change F (exteriorPower.ιMulti ℂ q (fun j => s.toSubmodule.mkQ (x j))) = 0
      rw [(exteriorPower.ιMulti ℂ q).map_coord_zero i
        ((Submodule.Quotient.mk_eq_zero s.toSubmodule).mpr hi), map_zero]
    · intro X hX x
      have he := LinearMap.congr_fun (h ⟨X, hX⟩) (quotientWedge s q x)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, quotientWedge_lie, map_sum] at he
      exact he

theorem exists_quotientWedge (f : relativeCochains π s q) :
    ∃ F : (W) →ₗ[ℂ] V, F.compAlternatingMap (quotientWedge s q) = f.val := by
  let p := s.toSubmodule
  obtain ⟨r, hr⟩ := Submodule.exists_isCompl p
  let a := r.subtype.comp (p.quotientEquivOfIsCompl r hr).toLinearMap
  have ha (z : Q) : p.mkQ (a z) = z := Submodule.mk_quotientEquivOfIsCompl_apply hr z
  refine ⟨exteriorPower.alternatingMapLinearEquiv (f.val.compLinearMap a), ?_⟩
  apply AlternatingMap.ext
  intro x
  rw [LinearMap.compAlternatingMap_apply, quotientWedge, AlternatingMap.compLinearMap_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact alternating_comp_section_eq p a ha f.val f.property.1 x

variable (b : Module.Basis I ℂ (⋀[ℂ]^q (L ⧸ s.toSubmodule))) (η : I → s →ₗ[ℂ] ℂ)
  (hb : ∀ i (X : s), exteriorPowerDerivation q (quotientAd s X) (b i) = η i X • b i)

include hb in
theorem relativeCochains_iff_basis (F : (W) →ₗ[ℂ] V) :
    F.compAlternatingMap (quotientWedge s q) ∈ relativeCochains π s q ↔
      ∀ i, F (b i) ∈ lieHomWeightSpace π (η i) := by
  rw [relativeCochains_iff_equivariant]
  constructor
  · intro h i
    rw [mem_lieHomWeightSpace]
    intro X
    simpa only [LinearMap.comp_apply, hb, map_smul] using LinearMap.congr_fun (h X) (b i)
  · intro h X
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hb, map_smul]
    exact mem_lieHomWeightSpace.mp (h i) X

/-- Relative cochains are independent choices of coefficient vectors of the weights
of a basis of the exterior power of the quotient. -/
def cochainWeightEquiv (hb : ∀ i (X : s),
    exteriorPowerDerivation q (quotientAd s X) (b i) = η i X • b i) :
    relativeCochains π s q ≃ₗ[ℂ] (∀ i, lieHomWeightSpace π (η i)) := by
  let T (f : ∀ i, lieHomWeightSpace π (η i)) := b.constr ℂ (fun i => (f i).val)
  have hT (f : ∀ i, lieHomWeightSpace π (η i)) (i : I) : T f (b i) = (f i).val :=
    b.constr_basis ℂ _ i
  let e : (∀ i, lieHomWeightSpace π (η i)) →ₗ[ℂ] relativeCochains π s q := {
    toFun f := ⟨(T f).compAlternatingMap (quotientWedge s q),
      (relativeCochains_iff_basis π s q b η hb _).mpr fun i => by rw [hT]; exact (f i).property⟩
    map_add' f g := by
      have h : T (f + g) = T f + T g := b.ext fun i => by simp only [LinearMap.add_apply, hT]; rfl
      apply Subtype.ext
      apply AlternatingMap.ext
      intro x
      exact LinearMap.congr_fun h (quotientWedge s q x)
    map_smul' c f := by
      have h : T (c • f) = c • T f := b.ext fun i => by simp only [LinearMap.smul_apply, hT]; rfl
      apply Subtype.ext
      apply AlternatingMap.ext
      intro x
      exact LinearMap.congr_fun h (quotientWedge s q x) }
  refine (LinearEquiv.ofBijective e ⟨?_, ?_⟩).symm
  · intro f g h
    have he : T f = T g := quotientWedge_ext s q fun x =>
      congrArg (fun z : relativeCochains π s q => z.val x) h
    exact funext fun i => Subtype.ext (by rw [← hT, ← hT, he])
  · intro z
    obtain ⟨F, hF⟩ := exists_quotientWedge π s q z
    have h := (relativeCochains_iff_basis π s q b η hb F).mp (hF.symm ▸ z.property)
    let f : ∀ i, lieHomWeightSpace π (η i) := fun i => ⟨F (b i), h i⟩
    have he : T f = F := b.ext fun i => hT f i
    exact ⟨f, Subtype.ext ((congrArg (fun U : (W) →ₗ[ℂ] V =>
      U.compAlternatingMap (quotientWedge s q)) he).trans hF)⟩

variable [LinearOrder I] (a : Module.Basis I ℂ (L ⧸ s.toSubmodule)) (α : I → s →ₗ[ℂ] ℂ)
  (ha : ∀ i (X : s), quotientAd s X (a i) = α i X • a i)

include ha in
theorem exterior_basis_weight (u : Set.powersetCard I q) (X : s) :
    exteriorPowerDerivation q (quotientAd s X) (a.exteriorPower q u) =
      (∑ i ∈ u.val, α i) X • a.exteriorPower q u := by
  let e : Fin q ≃ u.val := (Set.powersetCard.orderIsoOfFin u).toEquiv
  let x (i : Fin q) := a (e i)
  have hx (i : Fin q) : quotientAd s X (x i) = α (e i) X • x i := ha _ X
  have he : ∑ i, α (e i) X = (∑ i ∈ u.val, α i) X := by
    calc
      _ = ∑ i : u.val, α i X := Fintype.sum_equiv e _ _ fun _ => rfl
      _ = ∑ i ∈ u.val, α i X := Finset.sum_coe_sort u.val (fun i => α i X)
      _ = _ := (LinearMap.sum_apply u.val α X).symm
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  change exteriorPowerDerivation q (quotientAd s X) (exteriorPower.ιMulti ℂ q x) =
    (∑ i ∈ u.val, α i) X • exteriorPower.ιMulti ℂ q x
  rw [exteriorPowerDerivation_apply_ιMulti]
  simp only [hx, AlternatingMap.map_update_smul, Function.update_eq_self, ← Finset.sum_smul, he]

include ha in
theorem cochain_weight_formula [Fintype I]
    (hfin : ∀ χ : s →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace π χ)) :
    FiniteDimensional ℂ (relativeCochains π s q) ∧
      Module.finrank ℂ (relativeCochains π s q) =
        ∑ u : Set.powersetCard I q, Module.finrank ℂ (lieHomWeightSpace π (∑ i ∈ u.val, α i)) := by
  let e := cochainWeightEquiv π s q (a.exteriorPower q) (fun u => ∑ i ∈ u.val, α i)
    (exterior_basis_weight s q a α ha)
  let (u : Set.powersetCard I q) : FiniteDimensional ℂ (lieHomWeightSpace π (∑ i ∈ u.val, α i)) :=
    hfin _
  refine ⟨FiniteDimensional.of_injective e.toLinearMap e.injective, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]

end Langlands.RealReductive.Zuckerman
