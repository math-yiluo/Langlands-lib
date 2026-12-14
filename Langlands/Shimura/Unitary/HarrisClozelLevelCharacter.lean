import Langlands.Shimura.Unitary.HarrisClozelLevelAction
import Langlands.Shimura.LevelHeckeInversion
import Langlands.Representation.Hecke.CornerSimpleTraces
import Langlands.Representation.Hecke.UnimodularStar

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open MeasureTheory Langlands.Hecke

namespace Langlands.Shimura.HarrisClozel
open LevelHecke KottwitzLocal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (m : Measure G) [m.IsHaarMeasure]

local notation "H" => LevelHeckeAlgebra ℚ K.toSubgroup
local notation "C" => HeckeAlgebra.Corner m K hK
local notation "L" => (⟨K, hK⟩ : CompactOpenLevel G)

/-- The rational level algebra inside the Haar corner, normalized by the mass of the level. -/
def rationalCorner : H →+* C :=
  (LevelCorner.algEquiv m K hK).toAlgHom.toRingHom.comp
    (changeCoefficientRing K.toSubgroup (algebraMap ℚ ℂ))

theorem rationalCorner_apply (a : H) (x : G) :
    rationalCorner K hK m a x = (m.real (K : Set G) : ℂ)⁻¹ * complexHeckeFunction a x := by
  exact LevelCorner.toCorner_apply m K hK (changeCoefficientRing K.toSubgroup (algebraMap ℚ ℂ) a) x

theorem rationalCorner_inv (a : H) :
    rationalCorner K hK m (heckeInversion ℚ L a) = star (rationalCorner K hK m a) := by
  apply Subtype.ext
  apply HeckeAlgebra.ext
  intro x
  change rationalCorner K hK m _ x = star (rationalCorner K hK m a) x
  rw [HeckeAlgebra.Corner.star_apply, rationalCorner_apply, rationalCorner_apply]
  have he : complexHeckeFunction (heckeInversion ℚ L a) x = complexHeckeFunction a x⁻¹ :=
    congrArg (fun r : ℚ => (r : ℂ)) (heckeInversion_apply ℚ L a x)
  rw [he]
  simp [complexHeckeFunction]

/-- A complex character of a Haar corner restricted to the rational level algebra. -/
def rationalCharacter (χ : C →ₐ[ℂ] ℂ) : H →+* ℂ :=
  χ.toRingHom.comp (rationalCorner K hK m)

theorem rationalCharacter_injective : Function.Injective (rationalCharacter K hK m) := by
  intro χ ψ he
  let e := LevelCorner.algEquiv m K hK
  have hh : (χ.comp e.toAlgHom).toLinearMap = (ψ.comp e.toAlgHom).toLinearMap := by
    refine LinearMap.ext_on_range (span_range_changeCoefficientRing (algebraMap ℚ ℂ) L) ?_
    exact fun a => DFunLike.congr_fun he a
  ext x
  obtain ⟨a, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun hh a

variable (χ : HeckeAlgebra.Corner m K hK →ₐ[ℂ] ℂ)

theorem rationalCharacter_inv (hχ : ∀ a, χ (star a) = starRingEnd ℂ (χ a)) (a : H) :
    rationalCharacter K hK m χ (heckeInversion ℚ L a) =
      starRingEnd ℂ (rationalCharacter K hK m χ a) := by
  change χ (rationalCorner K hK m _) = starRingEnd ℂ (χ _)
  rw [rationalCorner_inv, hχ]

theorem rationalCharacter_integrated [T2Space G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (hχ : ∀ (f : C) (x : fixedVectors ρ K.toSubgroup),
      cornerAction m ρ hρ K hK f x = χ f • x) (a : H) :
    integratedAction m ρ hρ (rationalTest K hK a) =
      rationalCharacter K hK m χ a • integratedAction m ρ hρ (TestFunction.subgroupIndicator K hK) := by
  apply (scalar_iff_integrated K hK a m ρ hρ _).mp
  intro v
  apply Subtype.ext
  rw [LevelCorner.toCorner_action m K hK ρ hρ]
  exact congrArg Subtype.val (hχ (rationalCorner K hK m a) v)

end Langlands.Shimura.HarrisClozel
