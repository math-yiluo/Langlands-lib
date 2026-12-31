import Langlands.Stabilization.Elliptic.AdelicTorusPoints
import Langlands.Stabilization.Elliptic.AdelicTorusUnits
import Langlands.ClassFieldTheory.Global.CohomologyMaps

/-! # Integral trivializations over unramified completions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Stabilization.Elliptic.AdelicLocalization

open GroupScheme GroupScheme.TorusPointsTensorGalois ClassFieldTheory.Global
open Global.AdelicFunctoriality Galois
open scoped Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [IsGalois F E] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (hs : IsSplitTorus (baseChanged F E T).toGrp) (v : FinPl F)

abbrev Dec := Gal((above F E v).adicCompletion E/v.adicCompletion F)

abbrev decMap := FundamentalClass.decompositionHom v (above F E v)

/-- Restriction through the completion embedding of the chosen place. -/
def resDec : Γ F (.inl v) →* Dec F E v :=
  letI := (inc F E v).toAlgebra
  letI : IsScalarTower (v.adicCompletion F) ((above F E v).adicCompletion E)
      (AlgebraicClosure (v.adicCompletion F)) :=
    IsScalarTower.of_algebraMap_eq fun a => ((inc F E v).commutes a).symm
  (AlgEquiv.restrictNormalHom ((above F E v).adicCompletion E) :
    Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F) →* Dec F E v)

theorem resDec_surjective : Function.Surjective (resDec F E v) := by
  let := (inc F E v).toAlgebra
  let : IsScalarTower (v.adicCompletion F) ((above F E v).adicCompletion E)
      (AlgebraicClosure (v.adicCompletion F)) :=
    IsScalarTower.of_algebraMap_eq fun a => ((inc F E v).commutes a).symm
  change Function.Surjective (AlgEquiv.restrictNormalHom ((above F E v).adicCompletion E) :
    Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F) →* Dec F E v)
  exact AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure (v.adicCompletion F))

theorem resDec_apply (τ : Γ F (.inl v)) (x : (above F E v).adicCompletion E) :
    inc F E v (resDec F E v τ x) = τ (inc F E v x) := by
  let := (inc F E v).toAlgebra
  let : IsScalarTower (v.adicCompletion F) ((above F E v).adicCompletion E)
      (AlgebraicClosure (v.adicCompletion F)) :=
    IsScalarTower.of_algebraMap_eq fun a => ((inc F E v).commutes a).symm
  exact AlgEquiv.restrictNormal_commutes (show Gal(AlgebraicClosure (v.adicCompletion F)/
    v.adicCompletion F) from τ) ((above F E v).adicCompletion E) x

theorem decMap_resDec (τ : Γ F (.inl v)) :
    decMap F E v (resDec F E v τ) = d F E (.inl v) τ := by
  apply AlgEquiv.ext
  intro a
  apply (j F E (.inl v)).injective
  have h (x : E) : inc F E v (algebraMap E ((above F E v).adicCompletion E) x) =
      j F E (.inl v) x := completionEmbeddingOfAlgHom_algebraMap (v := v) _ x
  change j F E (.inl v) (decMap F E v (resDec F E v τ) a) = j F E (.inl v) (d F E (.inl v) τ a)
  rw [d_apply, ← h, ← h, decMap, algebraMap_decompositionHom, resDec_apply]

abbrev decLat := Rep.res (decMap F E v) (latticeRepresentation F E T)
abbrev decTensor := localUnitsRepresentation v (above F E v) ⊗ decLat F E T v

private theorem localUnits_act (τ : Γ F (.inl v)) (u : IU F E v) :
    uInc F E v ((localUnitsRepresentation v (above F E v)).ρ (resDec F E v τ) u) =
      uAct F (.inl v) τ (uInc F E v u) := by
  apply Additive.toMul.injective
  apply Units.ext
  exact resDec_apply F E v τ u.toMul.val.val

private theorem tInc_act (τ : Γ F (.inl v)) (y : IT F E T v) :
    tInc F E (Lat F E T) v ((decTensor F E T v).ρ (resDec F E v τ) y) =
      tAct F E (action F E T) (.inl v) τ (tInc F E (Lat F E T) v y) := by
  induction y using TensorProduct.inductionOn with
  | tmul u a =>
    change tInc F E (Lat F E T) v
      (((localUnitsRepresentation v (above F E v)).ρ (resDec F E v τ) u : IU F E v) ⊗ₜ[Z.{u}]
        action F E T (decMap F E v (resDec F E v τ)) a) = _
    simp only [tInc, tAct, TensorProduct.map_tmul, localUnits_act, decMap_resDec, LinearMap.id_apply]
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem intEval_act (τ : Γ F (.inl v)) (y : IT F E T v) :
    intEval F E T hs v ((decTensor F E T v).ρ (resDec F E v τ) y) =
      Additive.ofMul (τ • (intEval F E T hs v y).toMul) := by
  simp only [intEval, LinearMap.comp_apply, LinearEquiv.coe_coe, tInc_act, eval_act]

/-- A local cocycle which factors through the finite level and takes integral
values has an integral trivialization at every unramified place. -/
theorem unramified_trivial (he : (above F E v).asIdeal.ramificationIdx (𝓞 F) = 1)
    (z : Γ F (.inl v) → LP F T (.inl v))
    (hz : ∀ σ τ, z (σ * τ) = z σ * σ • z τ)
    (hi : ∀ σ, z σ ∈ integral F E T hs v)
    (hf : ∀ σ τ, d F E (.inl v) σ = d F E (.inl v) τ → z σ = z τ) :
    ∃ x ∈ integral F E T hs v, ∀ τ, z τ = x * (τ • x)⁻¹ := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := coords F E T hs
  let := Fintype.ofFinite I
  have : Module.Free Z.{u} (decLat F E T v) := Module.Free.of_equiv e.symm
  choose s hs' using resDec_surjective F E v
  have hu (g : Dec F E v) : ∃ y : IT F E T v,
      intEval F E T hs v y = Additive.ofMul (z (s g)) := hi (s g)
  choose y hy using hu
  have hy' (τ : Γ F (.inl v)) : intEval F E T hs v (y (resDec F E v τ)) = Additive.ofMul (z τ) := by
    rw [hy]
    apply congrArg Additive.ofMul
    exact hf _ _ (by rw [← decMap_resDec, hs', decMap_resDec])
  have hc (g h : Dec F E v) : y (g * h) =
      (show IT F E T v from (decTensor F E T v).ρ g (y h)) + y g := by
    obtain ⟨σ, rfl⟩ := resDec_surjective F E v g
    obtain ⟨τ, rfl⟩ := resDec_surjective F E v h
    apply intEval_injective F E T hs v
    rw [← map_mul, hy', map_add, intEval_act, hy', hy', toMul_ofMul, hz, ofMul_mul, add_comm]
  obtain ⟨t, ht⟩ := integral_coboundary v (above F E v) he (decLat F E T v) y hc
  refine ⟨(intEval F E T hs v t).toMul⁻¹, (integral F E T hs v).inv_mem ⟨t, rfl⟩, ?_⟩
  intro τ
  have h := hy' τ
  rw [ht, map_sub, intEval_act] at h
  apply_fun Additive.toMul at h
  rw [toMul_sub, toMul_ofMul, toMul_ofMul, div_eq_mul_inv] at h
  rw [← h, smul_inv', inv_inv, mul_comm]

omit [IsGalois F E] in
theorem eventually_unramified :
    ∀ᶠ v in cofinite, (above F E v).asIdeal.ramificationIdx (𝓞 F) = 1 :=
  above_cofinite F E (P := fun w => w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (eventually_cofinite.mpr (ClassFieldTheory.Global.finite_setOf_ramificationIdx_ne_one F E))

end Langlands.Stabilization.Elliptic.AdelicLocalization
