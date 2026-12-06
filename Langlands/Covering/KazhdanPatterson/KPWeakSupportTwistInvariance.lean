import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupport
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDeterminantTwist
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorFactorCuspidality
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalWeakSupport
import Langlands.Representation.Classification.SupercuspidalSupport

/-! # Weak cuspidal supports of weakly equivalent representations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- Weakly equivalent genuine representations have the same weak cuspidal supports. -/
theorem IsKPWeakCuspidalSupport.of_isKPWeaklyEquivalent {s : ℕ}
    {π π' : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε}
    (hw : letI := (D s).topology
      IsKPWeaklyEquivalent (inl (𝒢 s)) (projection (𝒢 s)) (D s).continuous_projection
        (projection_inl (𝒢 s)) n hn ε π π')
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε π S) :
    IsKPWeakCuspidalSupport hn hA K H c D ε π' S := by
  let := (D s).topology
  obtain ⟨χ, hχ, ⟨e⟩⟩ := hw
  obtain ⟨C, hC, m, ω, ρs, hρs, ρ, hρ, hcusp, ⟨f, hf⟩, rfl⟩ := hS
  have hfc : ∀ i, letI := (D (C.size i)).topology
      IsKPQuasicuspidal (𝒢 (C.size i)) (D (C.size i)) hn (ρs i).obj.representation :=
    fun i => isKPQuasicuspidal_factor_of_kpMetaplecticTensor hn C (𝒢 s) (D s) _ H c m
      (fun i => D (C.size i)) ε hA hC ρs ω ρ hρ hcusp i (hρs i)
  obtain ⟨τ', hτ', ⟨e'⟩⟩ := kpDeterminantTwist_induced_product (r := s) χ hχ hC ρs m ω _ ρ hρ
    ⟨Iso.refl _⟩
  refine ⟨C, hC, m, _, ρs, hρs, τ', hτ', ?_, ?_, rfl⟩
  · exact isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct _ (D s) hn ε C hC _ H c m
      hA _ _ hfc _ τ' hτ'
  · let g := (kpDeterminantTwist (inl (𝒢 s)) (projection (𝒢 s)) (D s).continuous_projection
      (projection_inl (𝒢 s)) n hn ε χ hχ).map (ObjectProperty.homMk f)
    refine ⟨e.inv.hom ≫ g.hom ≫ e'.hom.hom, ?_⟩
    rw [SmoothRep.hom_comp, SmoothRep.hom_comp]
    refine (SmoothRep.hom_hom_injective ((ObjectProperty.ι _).mapIso e')).comp ?_
    refine Function.Injective.comp ?_
      (SmoothRep.hom_hom_injective ((ObjectProperty.ι _).mapIso e).symm)
    exact hf

end Langlands.KazhdanPatterson
