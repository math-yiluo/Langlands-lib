import Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDensityRecovery
import Langlands.BaseChange.SubgroupCharacter.DeterminantPreimageRegularValues
import Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityStatement
import Langlands.BaseChange.TwistedCharacter.TwistedOrbitClosure
import Langlands.BaseChange.RegularOrbitParameters
import Langlands.HarmonicAnalysis.Distribution.LocalValuesDensity

/-!
# Local integrability of the characters of `det⁻¹(N)` from the Lie algebra assertions

The closure of every conjugacy class of `det⁻¹(N) ⊆ GL_n(F)` contains a semisimple element
(`exists_semisimple_mem_closure_determinantPreimageConjugates`). With the local densities at
semisimple points and the character values at regular semisimple points, this gives the
Library's `DeterminantPreimageCharacterLocalIntegrabilityStatement` from Fourier regularity and
conic finiteness for the open subgroups of finite index of the units of semisimple algebras
(`determinantPreimageCharacterFromLie`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis UnitConjugation JacquetLanglands Set Function
  _root_.Topology

section OrbitClosure

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) (N : Subgroup Fˣ)

local notation "G" => GeneralLinear n F
local notation "H" => N.comap (GeneralLinear.determinant (n := n) (R := F))

/-- The closure of the conjugacy class in `det⁻¹(N)` of every element of `det⁻¹(N)` contains an
element whose conjugation operator on the matrix algebra is semisimple, for an open subgroup `N`
of finite index. -/
theorem exists_semisimple_mem_closure_determinantPreimageConjugates
    (hN : IsOpen (N : Set Fˣ)) [N.FiniteIndex] (x : H) :
    ∃ y ∈ closure (range fun a : H => a * x * a⁻¹),
      Module.End.IsSemisimple (unitConjugationAlgEquiv (F := F) (y : G)).toLinearMap := by
  have := LocalFieldTopology.generalLinear_t2Space F n
  have hHo : IsOpen ((H : Subgroup G) : Set G) :=
    hN.preimage (GeneralLinear.determinantContinuous (n := n) (R := F)).continuous
  have hHc : IsClosed ((H : Subgroup G) : Set G) := Subgroup.isClosed_of_isOpen _ hHo
  obtain ⟨ε, hε, hss⟩ : ∃ ε ∈ closure (range fun g : G => g * (x : G) *
      (entrywiseAut (1 : F ≃ₐ[F] F) n g)⁻¹),
      Module.End.IsSemisimple (twistedMatrixConj (1 : F ≃ₐ[F] F) ε).toLinearMap := by
    let := LocalGalois.localNormedField F
    have := LocalGalois.localNormedField_complete F
    exact twistedSemisimpleOrbitClosure F F 1 1 n one_pos (one_pow 1) (x : G)
  have : Finite (G ⧸ (H : Subgroup G)) := Subgroup.finite_quotient_of_finiteIndex
  let c : G ⧸ (H : Subgroup G) → G := Quotient.out
  let S : Set G := range fun a : H => ((a * x * a⁻¹ : H) : G)
  let e (q : G ⧸ (H : Subgroup G)) : G ≃ₜ G := Homeomorph.mulLeft (c q) |>.trans
    (Homeomorph.mulRight (c q)⁻¹)
  have hsub : (range fun g : G => g * (x : G) * (entrywiseAut (1 : F ≃ₐ[F] F) n g)⁻¹) ⊆
      ⋃ q, e q '' S := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (H : Subgroup G) g
    refine mem_iUnion.mpr ⟨(g : G ⧸ (H : Subgroup G)), ⟨h⁻¹ * x * h⁻¹⁻¹, ⟨h⁻¹, rfl⟩, ?_⟩⟩
    change c _ * ((h⁻¹ * x * h⁻¹⁻¹ : H) : G) * (c _)⁻¹ = g * (x : G) * (entrywiseAut 1 n g)⁻¹
    rw [entrywiseAut_one_apply]
    change (QuotientGroup.mk g : G ⧸ (H : Subgroup G)).out * _ *
      ((QuotientGroup.mk g : G ⧸ (H : Subgroup G)).out)⁻¹ = _
    rw [hh]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    group
  have hε' : ε ∈ ⋃ q, e q '' closure S := by
    have h := closure_mono hsub hε
    rwa [closure_iUnion_of_finite, iUnion_congr fun q => ((e q).image_closure S).symm] at h
  obtain ⟨q, z, hz, hzε⟩ := mem_iUnion.mp hε'
  have hzH : z ∈ closure S := hz
  have hS : S = Subtype.val '' range fun a : H => a * x * a⁻¹ := by
    rw [← range_comp]
    rfl
  have hce : IsClosedEmbedding (Subtype.val : H → G) := hHc.isClosedEmbedding_subtypeVal
  rw [hS, hce.closure_image_eq] at hzH
  obtain ⟨y, hy, rfl⟩ := hzH
  refine ⟨y, hy, ?_⟩
  have hyε : (y : G) = (c q)⁻¹ * ε * c q := by
    rw [← hzε]
    change _ = (c q)⁻¹ * (c q * (y : G) * (c q)⁻¹) * c q
    group
  let eL := (unitConjugationAlgEquiv (F := F) (c q)⁻¹).toLinearEquiv
  refine (LinearEquiv.isSemisimple_iff _ _ eL ?_).mp hss
  apply LinearMap.ext
  intro X
  change ((c q)⁻¹ : G).val * (ε.val * X * (ε⁻¹ : G).val) * ((c q)⁻¹⁻¹ : G).val =
    (y : G).val * (((c q)⁻¹ : G).val * X * ((c q)⁻¹⁻¹ : G).val) * ((y : G)⁻¹ : G).val
  rw [show ((y : G)⁻¹ : G) = (c q)⁻¹ * ε⁻¹ * c q by rw [hyε]; group, hyε]
  simp only [inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]

end OrbitClosure

section Reduction

/-- Fourier regularity and conic finiteness for the open subgroups of finite index containing the
commutator subgroup of the units of semisimple algebras give the local integrability of the
characters of the subgroups `det⁻¹(N)` of `GL_n(F)`. -/
def DeterminantPreimageCharacterFromLieStatement.{u, uV} : Prop :=
  LieAlgebraSubgroupFourierRegularityStatement.{u, u} →
  LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, u} →
  DeterminantPreimageCharacterLocalIntegrabilityStatement.{u, uV}

/-- Local densities at the semisimple points and the closure of conjugacy classes give a global
character density (`exists_characterFunction_of_conjugacyClosure`); the character values at the
regular semisimple points make it locally constant there (`Distribution.regularValuesDensity`). -/
theorem determinantPreimageCharacterFromLie.{u, uV} :
    DeterminantPreimageCharacterFromLieStatement.{u, uV} := by
  intro hHC hConic
  have hSemi := subgroupSemisimpleDensityFromDescent.{u, uV}
    (subgroupDescendedDensityFromFourier.{u, uV} hHC hConic)
  intro F _ _ _ _ _ n N hN hNi
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let G := GeneralLinear n F
  let H := N.comap (GeneralLinear.determinant (n := n) (R := F))
  have hHo : IsOpen (H : Set G) :=
    hN.preimage (GeneralLinear.determinantContinuous (n := n) (R := F)).continuous
  have : LocallyCompactSpace H := hHo.locallyCompactSpace
  have : SecondCountableTopology G := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  have := LocalFieldTopology.t2Space F
  intro V _ _ ρ hρ hirr
  have hHi : H.FiniteIndex := inferInstance
  have hHcomm : commutator G ≤ H := fun g hg => by
    have h : GeneralLinear.determinant (n := n) (R := F) g = 1 :=
      Abelianization.commutator_subset_ker (GeneralLinear.determinant (n := n) (R := F)) hg
    change GeneralLinear.determinant (n := n) (R := F) g ∈ N
    rw [h]
    exact one_mem N
  obtain ⟨Ξ, hΞ, _⟩ := exists_characterFunction_of_conjugacyClosure (G := H) (ρ := ρ) (hρ := hρ)
    {s : H | Module.End.IsSemisimple (unitConjugationAlgEquiv (F := F) (s : G)).toLinearMap}
    (∅ : Set H) (by simp) (fun x => exists_semisimple_mem_closure_determinantPreimageConjugates
      F n N hN x) (by
      intro s hs
      obtain ⟨A, hA, hsA, Θ, hΘ⟩ := hSemi F n H hHo hHi hHcomm ρ hρ hirr s hs
      exact ⟨A, hA, hsA, Θ, hΘ, by simp⟩)
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let J := {μ : Measure H // μ.IsHaarMeasure}
  let D (μ : J) : Distribution H :=
    have := μ.property
    Character.distribution μ.val ρ hρ
  have hRo : IsOpen {x : H | IsRegularSemisimple (x : G)} :=
    (isOpen_regularSemisimple n).preimage continuous_subtype_val
  obtain ⟨θ', hθ', hreg⟩ := Distribution.regularValuesDensity (fun μ : J => μ.val) D
    {x : H | IsRegularSemisimple (x : G)} ⟨⟨Measure.haar, inferInstance⟩⟩ (fun μ => by
      have := μ.property
      infer_instance) (fun μ => by
      have := μ.property
      infer_instance) hRo ⟨Ξ, fun μ => by
      have := μ.property
      exact hΞ μ.val⟩ (fun x hx => by
      obtain ⟨c, hc⟩ := determinantPreimageRegularValues.{u, uV} F n N hN ρ hρ hirr x hx
      exact ⟨c, fun μ => by
        have := μ.property
        exact hc μ.val⟩)
  exact ⟨θ', fun μ hμ => hθ' ⟨μ, hμ⟩, hreg⟩

end Reduction

end Langlands.BaseChange
