import Langlands.Endoscopy.Rigid.Global.AdelicRestriction
import Langlands.Endoscopy.Rigid.Global.AdelicShapiro
import Langlands.Endoscopy.Rigid.Global.LocalComparison

/-! # Localizing homomorphisms from the adelic comparison

Recover the band comparison of Kaletha, *Global rigid inner forms*, §3.6,
from equality in the adelic cohomology of the two-term resolution.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.AdelicShapiro

open Galois AdelicComplex GeometricAdeles

universe u

variable {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {S : Tower F} (c : Cocycles F) (v : Place F)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "D" => Gal(AlgebraicClosure (Completion v)/Completion v)

theorem restrictBand_cocycle (s : Sections ι) (σ τ : D) :
    restrictBand ι v ((cocycle s c).val (decomp ι v σ, decomp ι v τ)) =
      geometricLocalization ι v ((c v).val (σ, τ)) := by
  let p := (cocycle s c).val (decomp ι v σ, decomp ι v τ)
  apply (extendBand ι v).injective
  rw [extendBand_geometricLocalization]
  refine Subtype.ext (funext fun i => LevelPoints.ext fun φ => ?_)
  change (LevelPoints.extendEquiv ι i v (proj ι i _ (restrictBand ι v p))).eval φ = _
  rw [restrictBand_eval]
  have e := restrict_cocycle s c i v φ σ τ
  change evaluateUnit ι v 1 ((proj ι i _ p).eval ((1 : Γ)⁻¹ • φ)) = _ at e
  rw [inv_one, one_smul] at e
  exact e

/-- A continuous cochain comparing the two transported factor sets. -/
theorem exists_cochain {d : BandCocycle ι} (h : d.toClass.adelicImage S = adelicClass ι c S) :
    ∃ b : D → P ι (AlgebraicClosure F), Continuous b ∧ ∀ σ τ,
      geometricLocalization ι v ((c v).val (σ, τ)) * b (σ * τ) =
        b σ * (decomp ι v σ • b τ) * d.val (decomp ι v σ, decomp ι v τ) := by
  have hw : Nonempty (Change (ofBand S (cocycle (decompositionSection ι) c))
      (ofBand S d.adelize)) := Cocycle.toClass_eq_iff.mp h.symm
  obtain ⟨w⟩ := hw
  refine ⟨w.cochain v, w.continuous_cochain v, fun σ τ => ?_⟩
  rw [← restrictBand_cocycle c v (decompositionSection ι), w.cochain_spec]
  rw [show d.adelize.val (decomp ι v σ, decomp ι v τ) =
    adelizeBand ι (d.val (decomp ι v σ, decomp ι v τ)) from rfl, restrictBand_adelize]

variable {E : PExtension ι} {ξ : BandH2 ι} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}

/-- A section of the local extension with the prescribed factor set. -/
def Represents (W : UExtension (Completion v) (AlgebraicClosure (Completion v))) : Prop :=
  ∃ s : D → W.carrier, Continuous s ∧ (∀ σ, W.proj (s σ) = σ) ∧
    ∀ σ τ, W.incl ((c v).val (σ, τ)) = s σ * s τ * (s (σ * τ))⁻¹

/-- The adelic equality suffices to make a continuous local comparison. -/
theorem nonempty_localComparison (h : ξ.adelicImage S = adelicClass ι c S)
    (hE : E.Represents ξ) (hW : Represents c v W) : Nonempty (LocalComparison v E W) := by
  obtain ⟨d, t, rfl, ht, hpt, hft⟩ := hE
  obtain ⟨s, hs, hps, hfs⟩ := hW
  obtain ⟨b, hb, he⟩ := exists_cochain c v h
  exact ⟨⟨s, hs, hps, fun σ τ => (c v).val (σ, τ), hfs, t, ht, hpt, d, hft, b, hb, he⟩⟩

/-- A homomorphism as in (3.20) covering the decomposition map and inducing
geometric localization on the kernel. -/
def localizingMap (h : ξ.adelicImage S = adelicClass ι c S)
    (hE : E.Represents ξ) (hW : Represents c v W) : LocalizingMap v E W :=
  (Classical.choice (nonempty_localComparison c v h hE hW)).localizingMap

end Langlands.Endoscopy.Rigid.Global.AdelicShapiro
