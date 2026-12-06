import Langlands.Shimura.PEL.HarrisKottwitzDualCentreLocalization
import Langlands.ClassFieldTheory.Global.LocalUnitVanishing
import Langlands.Galois.RestrictedRamification.PlaceEmbeddings
import Mathlib.FieldTheory.Galois.Profinite

/-! # Localization for the absolute Galois action on a quadratic dual centre -/

noncomputable section

open NumberField IsDedekindDomain IntermediateField Langlands.Global.AdelicFunctoriality
open scoped Topology NumberField Pointwise Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

private theorem exists_level_eq_of_restrictNormalHom_eq
    {K Ω B : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [CommGroup B]
    (ε : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod 2)) (a : (Ω ≃ₐ[K] Ω) → B)
    (hε : IsLocallyConstant ε) (ha : IsLocallyConstant a)
    (hc : ∀ s t, a (s * t) = a s * quadraticAction ε s (a t)) :
    ∃ L : FiniteGaloisIntermediateField K Ω, ∀ {s t : Ω ≃ₐ[K] Ω},
      AlgEquiv.restrictNormalHom L s = AlgEquiv.restrictNormalHom L t →
        ε s = ε t ∧ a s = a t := by
  have ha₁ : a 1 = 1 := by
    have h : a 1 = a 1 * a 1 := by simpa [quadraticAction] using hc 1 1
    apply mul_left_cancel (a := a 1)
    rw [mul_one, ← h]
  let U := {s : Ω ≃ₐ[K] Ω | ε s = 1} ∩ {s : Ω ≃ₐ[K] Ω | a s = 1}
  have hU : U ∈ 𝓝 (1 : Ω ≃ₐ[K] Ω) :=
    ((hε.isOpen_fiber 1).inter (ha.isOpen_fiber 1)).mem_nhds ⟨map_one ε, ha₁⟩
  obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois U).mp hU
  refine ⟨L, fun {s t} hst => ?_⟩
  have hfix : s⁻¹ * t ∈ L.fixingSubgroup :=
    (FiniteGaloisIntermediateField.mem_fixingSubgroup_iff _ L).mpr (by
      rw [map_mul, map_inv, hst, inv_mul_cancel])
  have ⟨hεst, hast⟩ := hL hfix
  have hεeq : ε s = ε t := by
    change ε (s⁻¹ * t) = 1 at hεst
    rwa [map_mul, map_inv, inv_mul_eq_one] at hεst
  have haeq : a t = a s := by
    calc
      a t = a (s * (s⁻¹ * t)) := by rw [mul_inv_cancel_left]
      _ = a s * quadraticAction ε s (a (s⁻¹ * t)) := hc _ _
      _ = a s := by
        change a (s⁻¹ * t) = 1 at hast
        simp [hast, quadraticAction]
  exact ⟨hεeq, haeq.symm⟩

section Local

variable {K : Type*} [Field K] [NumberField K]
  (L : FiniteGaloisIntermediateField K (AlgebraicClosure K)) [NumberField L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

local notation "Kv" => v.adicCompletion K
local notation "Lw" => w.adicCompletion L
local notation "Ωv" => AlgebraicClosure Kv

private theorem exists_decompositionHom_lift_of_mem_stabilizer
    (s : L ≃ₐ[K] L) (hs : s ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) :
    ∃ (ι : AlgebraicClosure K →ₐ[K] Ωv) (g : Ωv ≃ₐ[Kv] Ωv),
      AlgEquiv.restrictNormalHom L (Langlands.Galois.decompositionHom Kv ι g) = s := by
  obtain ⟨t, ht⟩ :=
    (Langlands.ClassFieldTheory.Global.mem_range_decompositionHom_iff_mem_stabilizer v w s).mpr hs
  let : FiniteDimensional Kv Lw := FiniteExtension.local_finite v w
  let e : Lw →ₐ[Kv] Ωv := IsAlgClosed.lift
  let eL : L →ₐ[K] Ωv := (e.restrictScalars K).comp (IsScalarTower.toAlgHom K L Lw)
  obtain ⟨ι, hι⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (E := AlgebraicClosure K) eL
  let : Algebra Lw Ωv := e.toRingHom.toAlgebra
  let : IsScalarTower Kv Lw Ωv := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  let g : Ωv ≃ₐ[Kv] Ωv := t.liftNormal Ωv
  refine ⟨ι, g, ?_⟩
  rw [← Langlands.Galois.decompositionHom_comp_val ι L.toIntermediateField g]
  apply (Langlands.Galois.decompositionHom_eq_iff _ _ _).mpr
  intro x
  change (ι.domRestrict L) (s x) = g ((ι.domRestrict L) x)
  change ι.domRestrict L = eL at hι
  rw [hι]
  change algebraMap Lw Ωv (algebraMap L Lw (s x)) =
    t.liftNormal Ωv (algebraMap Lw Ωv (algebraMap L Lw x))
  rw [AlgEquiv.liftNormal_commutes]
  apply congrArg (algebraMap Lw Ωv)
  rw [← ht]
  exact AlgEquiv.restrictNormal_commutes (t.restrictScalars K) L x

end Local

/-- A locally constant cocycle for the quadratic action on a commutative
centre is trivial if it is trivial at the finite places. -/
theorem exists_global_coboundary_of_local_quadraticAction
    {K B : Type*} [Field K] [NumberField K] [CommGroup B]
    (ε : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Multiplicative (ZMod 2))
    (a : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → B)
    (hε : IsLocallyConstant ε) (ha : IsLocallyConstant a)
    (hc : ∀ s t, a (s * t) = a s * quadraticAction ε s (a t))
    (hlocal : ∀ (v : HeightOneSpectrum (𝓞 K))
      (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)),
      ∃ z, ∀ g : AlgebraicClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K]
          AlgebraicClosure (v.adicCompletion K),
        let s := Langlands.Galois.decompositionHom (v.adicCompletion K) ι g
        a s = z⁻¹ * quadraticAction ε s z) :
    ∃ z, ∀ s, a s = z⁻¹ * quadraticAction ε s z := by
  obtain ⟨L, hL⟩ := exists_level_eq_of_restrictNormalHom_eq ε a hε ha hc
  let : NumberField L := NumberField.of_module_finite K L
  apply exists_global_coboundary_of_quadraticAction ε a hc
  intro s
  obtain ⟨v, _, w, hvw, _, hfrob⟩ :=
    Langlands.Global.chebotarevPrimeRealizationStatement K L (AlgEquiv.restrictNormalHom L s) ∅
  let := hvw
  have hs : AlgEquiv.restrictNormalHom L s ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal :=
    IsArithFrobAt.mem_stabilizer (R := 𝓞 K) hfrob
  obtain ⟨ι, g, hg⟩ := exists_decompositionHom_lift_of_mem_stabilizer L v w _ hs
  obtain ⟨z, hz⟩ := hlocal v ι
  have ⟨hεg, hag⟩ := hL hg
  refine ⟨z, ?_⟩
  simpa only [quadraticAction, hεg, hag] using hz g

end Langlands.Shimura.KottwitzGlobal
