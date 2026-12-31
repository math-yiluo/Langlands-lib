import Langlands.Stabilization.Geometric.FullHeckeStable
import Langlands.Stabilization.Geometric.RegularStableEpsilon

/-! # Stable restriction for almost compact Levi products -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests RegularOrbit StableShift LeviMeasuredPlaces

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)
    (P : HaarFamily W V) (l : GlobalLeviEmbedding M G) (s : Finset V)
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)

local notation "D" => measuredPlaces K frame hζ

/-- Values on all tuples of finite measured stable fibres, before height restriction. -/
abbrev leviValues (K : ArchCompact W V) :=
  (measuredPlaces K frame hζ).rowValues (P.fibreRows K frame hζ) l s

variable {P} {δ : ζ.RegularStableClass V} (R : ∀ i, P.Fibre i)
    (hR : ∀ i, Occurs δ i (R i).point)

include hw hR in
theorem levi_weighted (f : (D).places.functions l s) :
    (fibreCharacter ζ R : ℂ) * P.leviValues frame hζ l s K f R =
      (ζ.onPlaces V (N.lifts δ).centralOffset : ℂ) * (basisScale N δ : ℂ) *
        stableRead N ((D).stableSpan l s hV hp c B f) δ := by
  let h := measuredPlaces_cover K frame hζ
  have H := P.table_span h N hw l s hp c f (componentsOf δ) (joint_components δ)
  rw [P.table_components] at H
  change (P.multiplier h N hw δ : ℂ) * stableRead N ((D).stableSpan l s hV hp c B f) δ = _ at H
  rw [P.multiplier_eq h N hw,Units.val_mul] at H
  refine Eq.trans ?_ H.symm
  clear H
  induction f using LeviEpsilon.functions_induction (D).places.tests (D).places.embed s
      ((D).places.special l s) (D).places.ordinary with
  | prod f v g _ _ hf =>
    have hfib := LeviEpsilon.regular_product (P.fibreTests K frame hζ) (D).places.embed
      (D).places.faithful s ((D).places.special l s) (D).places.ordinary f g hf
    have hproj := LeviEpsilon.regular_product (P.projectionTests h) (D).places.embed
      (D).places.faithful s ((D).places.special l s) (D).places.ordinary f g hf
    refine (congrArg ((fibreCharacter ζ R : ℂ) * ·) (congrFun hfib R)).trans
      (Eq.trans ?_ (congrFun hproj (componentsOf δ)).symm)
    change ((∏ i : V, ζ.localCharacter i.val (offset (W.localTorus i.val) (R i).point) : ℂˣ) : ℂ) *
      (∏ i, (P.fibreTests K frame hζ i).orbital (R i) (g i)) =
      ∏ i, (P.projectionTests h i).orbital (componentsOf δ i) (g i)
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [P.fibre_value, ← projectionIntegral_eq (P.regularImages N hw) i _ hV h]
    exact (projection_sum (P.regularImages N hw) hV i (hR i) (R i).reps (R i).compatible
      ((D).places.heckeFactor i (g i))).symm
  | zero => rw [map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, mul_zero]
  | add _ _ hf hg => rw [map_add, map_add, Pi.add_apply, Pi.add_apply, mul_add, hf, hg]
  | smul a _ hf => rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, mul_smul_comm, hf]

include hw in
theorem levi_coherent (b : ↥δ.orbits) (he : ∀ i, (R i).point = (N.lifts δ).localPoint b i)
    (f : (D).places.functions l s) :
    P.leviValues frame hζ l s K f R = scaledRead N (basisScale N) ((D).stableSpan l s hV hp c B f) δ := by
  have hc : fibreCharacter ζ R = ζ.onPlaces V (N.lifts δ).centralOffset := by
    unfold fibreCharacter
    congr 1
    funext i
    rw [he,DistributionBasis.RegularLifts.offset_localPoint]
  have hr (i : V) : Occurs δ i (R i).point := by rw [he]; exact (N.lifts δ).occurs b i
  have H := levi_weighted frame hζ l s hp c N hw R hr f
  rw [hc,mul_assoc] at H
  exact mul_left_cancel₀ (Units.ne_zero _) H

include hw in
theorem levi_kernel_iff (f : (D).places.functions l s) :
    (D).stableSpan l s hV hp c B f = 0 ↔
      ∀ (δ : ζ.RegularStableClass V) (R : ∀ i, P.Fibre i), (∀ i, Occurs δ i (R i).point) →
        P.leviValues frame hζ l s K f R = 0 := by
  constructor
  · intro hf δ R hr
    have e := levi_weighted frame hζ l s hp c N hw R hr f
    rw [hf,map_zero,Pi.zero_apply,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (Units.ne_zero _)
  intro hf
  apply scaledRead_injective N (basisScale N)
  rw [map_zero]
  funext δ
  obtain ⟨b,hb⟩ := δ.nonempty
  let a : ↥δ.orbits := ⟨b,hb⟩
  choose r hr using fun i => P.fibre_of_occurs (P.regularImages N hw) hV ((N.lifts δ).occurs a i)
  rw [← levi_coherent frame hζ l s hp c N hw r a hr]
  exact hf δ r (fun i => by rw [hr]; exact (N.lifts δ).occurs a i)

/-- Restrict the unrestricted stable quotient of the single-place span. -/
def restrictLevi (hw : P.OnLifts N) :
    ((D).places.functions l s ⧸ LinearMap.ker (P.leviValues frame hζ l s K)) →ₗ[ℂ] stableTarget B :=
  (LinearMap.ker (P.leviValues frame hζ l s K)).liftQ ((D).stableSpan l s hV hp c B) fun f hf =>
    (levi_kernel_iff frame hζ l s hp c N hw f).mpr fun _ r _ => congrFun (LinearMap.mem_ker.mp hf) r

theorem restrictLevi_mk (f : (D).places.functions l s) :
    restrictLevi frame hζ l s hp c N hw ((LinearMap.ker (P.leviValues frame hζ l s K)).mkQ f) =
      (D).stableSpan l s hV hp c B f := rfl

/-- Read the class at every tuple, including tuples outside the central height domain. -/
def leviRead (K : ArchCompact W V) (P : HaarFamily W V) :
    ((measuredPlaces K frame hζ).places.functions l s ⧸
      LinearMap.ker (P.leviValues frame hζ l s K)) →ₗ[ℂ] ((∀ i, P.Fibre i) → ℂ) :=
  (LinearMap.ker (P.leviValues frame hζ l s K)).liftQ (P.leviValues frame hζ l s K) le_rfl

theorem leviRead_injective : Function.Injective (leviRead frame hζ l s K P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f,rfl⟩ := (LinearMap.ker (P.leviValues frame hζ l s K)).mkQ_surjective x
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact hx

theorem restrictLevi_read (b : ↥δ.orbits) (he : ∀ i, (R i).point = (N.lifts δ).localPoint b i)
    (x : (D).places.functions l s ⧸ LinearMap.ker (P.leviValues frame hζ l s K)) :
    scaledRead N (basisScale N) (restrictLevi frame hζ l s hp c N hw x) δ =
      leviRead frame hζ l s K P x R := by
  obtain ⟨f,rfl⟩ := (LinearMap.ker (P.leviValues frame hζ l s K)).mkQ_surjective x
  exact (levi_coherent frame hζ l s hp c N hw R b he f).symm

theorem restrictLevi_eval (b : ↥B.Δ) (f : (D).places.functions l s) :
    B.stablyNull.liftQ (B.endoscopic b.val) b.property
      (restrictLevi frame hζ l s hp c N hw ((LinearMap.ker (P.leviValues frame hζ l s K)).mkQ f)) =
      B.endoscopic b.val ⟨f.val ∘ forgetHeight W V, ((D).places.bounds l s hp hV c f).2.1⟩ := rfl

end Langlands.Stabilization.Geometric.HaarFamily
