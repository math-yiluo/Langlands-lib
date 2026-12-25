import Langlands.Stabilization.Ordinary.Local.InverseTorusPairing
import Mathlib.Tactic.Group

/-! # The conjugating cocycle and inversion of its pairing -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.TransferFactor
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

set_option backward.isDefEq.respectTransparency false

private theorem quotientCommutes {H : Type*} [Group H] {g t h j : H}
    (hh : h * g * h⁻¹ = t) (hj : j * g * j⁻¹ = t) : Commute (h * j⁻¹) t := by
  show h * j⁻¹ * t = t * (h * j⁻¹)
  calc
    _ = h * g * j⁻¹ := by rw [← hj]; group
    _ = _ := by rw [← hh]; group

private theorem compareCocycles {H Γ : Type*} [Group H] [Group Γ]
    [MulDistribMulAction Γ H] (h j : H) (σ : Γ) :
    j * (σ • j)⁻¹ = (h * j⁻¹)⁻¹ * (h * (σ • h)⁻¹) * (σ • (h * j⁻¹)) := by
  rw [smul_mul', smul_inv']
  group

section Invariant

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

private theorem scInjective : Function.Injective (scTorusPoints F K a) := by
  let : IsClosedImmersion a.scInclusion.hom.hom.left :=
    isClosedSubgroup_subgroupIntersectionFst (a.covering ≫ a.derivedInclusion) a.isMaximal.2.1
  let : Mono a.scInclusion.hom.hom := Over.mono_of_mono_left _
  intro x y e
  exact (cancel_mono a.scInclusion.hom.hom).mp e

private theorem scEquivariant (σ : K ≃ₐ[F] K)
    (t : affinePoints a.scTorus.toGrp (CommAlgCat.of F K)) :
    scTorusPoints F K a (σ • t) = σ • scTorusPoints F K a t :=
  DFunLike.congr_fun (affinePointsTarget_naturality a.scTorus.toGrp a.scInclusion
    (CommAlgCat.ofHom σ.toAlgHom)).symm t

private theorem scLift (x : affinePoints a.cover (CommAlgCat.of F K))
    (t : affinePoints a.torus.toGrp (CommAlgCat.of F K))
    (e : torusPoints F K a t = coverPoints F K a x) :
    ∃ y, scTorusPoints F K a y = x := by
  let hp := subgroupIntersection_isPullback (a.covering ≫ a.derivedInclusion) a.inclusion
  exact ⟨hp.lift x t e.symm, hp.lift_fst x t e.symm⟩

private theorem uniqueInvariant
    (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (hreg : ∀ g : affinePoints G (CommAlgCat.of F K),
      Commute g (torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT)) →
      ∃ t, torusPoints F K a t = g)
    (c d : TorusH1 F K a.scTorus)
    (hc : IsInvariantClass F K a γG γT c) (hd : IsInvariantClass F K a γG γT d) : c = d := by
  obtain ⟨z, hz, ⟨h, hh, eh⟩, rfl⟩ := hc
  obtain ⟨w, hw, ⟨j, hj, ej⟩, rfl⟩ := hd
  obtain ⟨t, et⟩ := hreg _ (quotientCommutes hh hj)
  rw [← map_inv, ← map_mul] at et
  obtain ⟨q, eq⟩ := scLift F K a (h * j⁻¹) t et
  apply Subtype.ext
  refine Quotient.sound ⟨q, fun σ => ?_⟩
  change w.val σ = q⁻¹ * z.val σ * (σ • q)
  apply scInjective F K a
  rw [ej, map_mul, map_mul, map_inv, scEquivariant, eq, eh]
  exact compareCocycles h j σ

end Invariant

section Values

variable (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]

private theorem inverseValue (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (κ : fixedDual (torusAction F K T))
    (c : TorusH1 F K T) (v : ℂˣ) :
    HasTorusValue F K T κ⁻¹ c v⁻¹ ↔ HasTorusValue F K T κ c v := by
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := torusDuality F K T hT
  rw [← he, ← he, map_inv, map_inv, MonoidHom.inv_apply, inv_inj]

variable {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
  (γG : affinePoints G (CommAlgCat.of F F))
  (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))

private theorem invertDeltaWitness (s : Multiplicative (a.lattice K) →* ℂˣ) (v : ℂˣ)
    (h : IsDeltaIIIOneValue F K a γG γT s v) :
    IsDeltaIIIOneValue F K a γG γT s⁻¹ v⁻¹ := by
  obtain ⟨c, κ, hc, hκ, hv⟩ := h
  refine ⟨c, κ⁻¹, hc, ?_, (inverseValue F K _ a.scPreimage_isTorus κ c v⁻¹).2 hv⟩
  change κ.val⁻¹ = _
  rw [hκ]
  rfl

private theorem uniqueDeltaValue
    (hu : ∀ c d, IsInvariantClass F K a γG γT c → IsInvariantClass F K a γG γT d → c = d)
    (s : Multiplicative (a.lattice K) →* ℂˣ) (v w : ℂˣ)
    (hv : IsDeltaIIIOneValue F K a γG γT s v)
    (hw : IsDeltaIIIOneValue F K a γG γT s w) : v = w := by
  obtain ⟨c, κ, hc, hκ, hv⟩ := hv
  obtain ⟨d, κ', hd, hκ', hw⟩ := hw
  obtain rfl := hu c d hc hd
  have e : κ = κ' := Subtype.ext (hκ.trans hκ'.symm)
  subst κ'
  exact inv_injective
    ((existsUnique_hasTorusValue F K a.scTorus a.scPreimage_isTorus κ c).unique hv hw)

end Values

theorem inverseTorusPairing : InverseTorusPairingStatement.{u} := by
  intro F K _ _ _ _ _ _ _
  refine ⟨inverseValue F K, ?_⟩
  intro G a γG γT hreg
  have hu := uniqueInvariant F K a γG γT hreg
  refine ⟨hu, fun s => ?_⟩
  have hss : s⁻¹⁻¹ = s := MonoidHom.ext fun x => inv_inv (s x)
  refine ⟨fun v => ⟨?_, invertDeltaWitness F K a γG γT s v⟩, ?_⟩
  · intro hv
    simpa only [hss, inv_inv] using invertDeltaWitness F K a γG γT s⁻¹ v⁻¹ hv
  · classical
    by_cases h : ∃ v, IsDeltaIIIOneValue F K a γG γT s v
    · have hv := isDeltaIIIOneValue_deltaIIIOne F K a γG γT s h
      have hi := invertDeltaWitness F K a γG γT s _ hv
      exact uniqueDeltaValue F K a γG γT hu s⁻¹ _ _
        (isDeltaIIIOneValue_deltaIIIOne F K a γG γT s⁻¹ ⟨_, hi⟩) hi
    · have h' : ¬ ∃ v, IsDeltaIIIOneValue F K a γG γT s⁻¹ v := by
        rintro ⟨v, hv⟩
        apply h
        exact ⟨v⁻¹, by simpa only [hss] using invertDeltaWitness F K a γG γT s⁻¹ v hv⟩
      simp only [deltaIIIOne, dite_eq_right h, dite_eq_right h', inv_one]

end Langlands.Stabilization.Ordinary.Local
