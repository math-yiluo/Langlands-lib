import Langlands.Covering.KazhdanPatterson.KPSectionOrbitalTransport
import Langlands.Covering.KazhdanPatterson.KPCompletionLiftReduction
import Langlands.Covering.KazhdanPatterson.KPTraceCoverData

/-! # Realizing a local cover and coefficient character in an adelic cover -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open IsDedekindDomain NumberField KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl projection)
open Covering.BrylinskiDeligne (SteinbergGroup)
open private twistedCoverEquiv from Langlands.Covering.KazhdanPatterson.KPCompletionLiftReduction
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [NumberField K]
  {n r : ℕ} [NeZero n] {hζK : (primitiveRoots n K).Nonempty}
  {v : HeightOneSpectrum (𝓞 K)}
local notation "E" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)

/-- Compatibility of a local cover and its character with the twisted presentation
of the factor at a finite place. The isomorphism on roots can include inversion. -/
structure KPSectionPlaceEquiv (e : F ≃+* E)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (C : KPTraceCoverData hζK r c) where
  μ : rootsOfUnity n F ≃* rootsOfUnity n E
  pairing : ∀ a b, WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζK v
    (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) = μ (H a b)
  character : ∀ a, (kpFinitePlaceCoefficientCharacter hζK v C.ε.val C.ε.property).val (μ a) = ε.val a
  Φ : (κ.pointwiseMul (determinantTwist H c)).Extension ≃*
    (kpFinitePlaceTwistedCocycle hζK v c C.hc C.ρ).Extension
  proj : ∀ y, projection (kpFinitePlaceTwistedCocycle hζK v c C.hc C.ρ) (Φ y) =
    generalLinearRingEquiv e (projection (κ.pointwiseMul (determinantTwist H c)) y)
  coeff : ∀ a, Φ (inl (κ.pointwiseMul (determinantTwist H c)) a) =
    inl (kpFinitePlaceTwistedCocycle hζK v c C.hc C.ρ) (μ a)

namespace KPSectionPlaceEquiv

variable {e : F ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {C : KPTraceCoverData hζK r c}
  (P : KPSectionPlaceEquiv e κ H c ε C)
local notation "τ" => κ.pointwiseMul (determinantTwist H c)
local notation "τv" => kpFinitePlaceTwistedCocycle hζK v c C.hc C.ρ

/-- The two corrected stars correspond. -/
theorem map_star (hn : (n : F) ≠ 0) (x : GeneralLinear r F) :
    P.Φ (kpTwistedStarMap hn κ H c x) =
      kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζK v 0 C.hc C.ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζK v) c (generalLinearRingEquiv e x) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K _).injective
  exact kpTwistedStarMap_ringEquiv e P.μ hn _ κ _ H _ c P.pairing P.Φ P.proj P.coeff x

/-- The cover equivalence works with arbitrary local splitting topologies. -/
def continuousEquiv (he : Continuous e) (he' : Continuous e.symm)
    (D : LocalSplitData (projection (τ))) (Dv : LocalSplitData (projection (τv))) :
    letI := D.topology
    letI := Dv.topology
    (τ).Extension ≃ₜ* (τv).Extension := by
  letI := D.topology
  letI := Dv.topology
  have h := continuous_cover_equiv_of_projection (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : F) ≠ 0)
    D Dv P.Φ (BaseChange.generalLinearRingEquiv e he he') P.proj
  exact ⟨P.Φ, h.1, h.2⟩

end KPSectionPlaceEquiv

omit [CharZero F] in
/-- With a prescribed field isomorphism to the completion, one can choose adelic
data realizing the given Hilbert convention, Steinberg kernel map and coefficient character. -/
theorem exists_kpSectionPlaceEquiv (hζ : (primitiveRoots n F).Nonempty)
    (hζ' : (primitiveRoots n K).Nonempty) (e : F ≃+* E) (he : Continuous e) (he' : Continuous e.symm)
    (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hr : 1 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α a b, ψ (typeASteinbergDefect α a b) = H⁻¹ a b)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    ∃ C : KPTraceCoverData hζ' r c, Nonempty (KPSectionPlaceEquiv e
      (steinbergKPCocycle hc ψ n hn (fun a => Subtype.ext a.property) H 0) H c ε C) := by
  let hζv := primitiveRoots_finitePlaceCompletion_nonempty hζ' v
  let H' := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ' v
  let m := e.toMulEquiv.restrictRootsOfUnity n
  obtain ⟨μ, hμ⟩ : ∃ μ : rootsOfUnity n F ≃* rootsOfUnity n E,
      ∀ a b, H' (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) = μ (H a b) := by
    rcases hH with h₁ | h₂
    · refine ⟨m.trans (MulEquiv.inv _), fun a b => ?_⟩
      rw [h₁]
      exact congrArg Inv.inv (KTheory.hilbertNormResiduePairing_ringEquiv e he he' hζ hζv a b)
    · refine ⟨m, fun a b => ?_⟩
      simp only [h₂, MonoidHom.inv_apply, map_inv]
      exact congrArg Inv.inv (KTheory.hilbertNormResiduePairing_ringEquiv e he he' hζ hζv a b)
  let ψ' := μ.toMonoidHom.comp (ψ.comp (typeASteinbergKernelMap e.symm.toRingHom))
  have hρ (k : (typeASteinbergProjection r F).ker) :
      ψ' (typeASteinbergKernelMap e.toRingHom k) = μ (ψ k) := by
    have hk : typeASteinbergKernelMap e.symm.toRingHom (typeASteinbergKernelMap e.toRingHom k) = k :=
      Subtype.ext ((SteinbergGroup.congr (typeASteinbergData r) e).symm_apply_apply k.val)
    simp only [ψ', MonoidHom.comp_apply, hk, MulEquiv.coe_toMonoidHom]
  have hu (a : Eˣ) : Units.map e.toMonoidHom (Units.map e.symm.toMonoidHom a) = a :=
    Units.ext (e.apply_symm_apply a.val)
  have hψ' (α : TypeARoot (r + 1)) (a b : Eˣ) : ψ' (typeASteinbergDefect α a b) = H'⁻¹ a b := by
    change μ (ψ (typeASteinbergKernelMap e.symm.toRingHom (typeASteinbergDefect α a b))) = _
    rw [typeASteinbergKernelMap_defect, hψ]
    change μ (H (Units.map e.symm.toMonoidHom a) (Units.map e.symm.toMonoidHom b))⁻¹ = (H' a b)⁻¹
    rw [map_inv, ← hμ, hu, hu]
  let ε' : FaithfulCoefficientCharacter (rootsOfUnity n E) :=
    ⟨ε.val.comp μ.symm.toMonoidHom, ε.property.comp μ.symm.injective⟩
  obtain ⟨C, hC, hε⟩ := kpTraceCoverDataExistence K n hζ' v r hr c ψ' hψ' ε'
  have hρC (k : (typeASteinbergProjection r F).ker) :
      kpFinitePlaceKernelCharacter hζ' v C.ρ (typeASteinbergKernelMap e.toRingHom k) = μ (ψ k) := by
    rw [hC, hρ]
  obtain ⟨Φ, hp, hi⟩ := twistedCoverEquiv e μ hn (kpFinitePlace_natCast_ne_zero v)
    hc (C.hc (.inl v)) ψ (kpFinitePlaceKernelCharacter hζ' v C.ρ) hρC H H' c hμ
  refine ⟨C, ⟨⟨μ, hμ, ?_, Φ, hp, hi⟩⟩⟩
  intro a
  rw [hε]
  exact congrArg ε.val (μ.symm_apply_apply a)

end Langlands.KazhdanPatterson
