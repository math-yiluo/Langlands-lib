import Langlands.Global.AdelicNormOneProjectionEnveloping
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Stabilization.Ordinary.Spectral.CentralCutoff

/-! Constructing the ambient smooth extension from slices through norm-one points. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 120000

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.CompactReproduction

open PositiveRealTorus CentralFibre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "B" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "I∞" => InfiniteAdelicGroupPoints F G
local notation "D" => FiniteAdelicGroupPoints F G

/-- A finite level acting inside the norm-one group, and smooth extensions of
its archimedean slices along the height-zero directions. -/
structure Slices (p : H → ℂ) : Prop where
  continuous : Continuous p
  level : ∃ L : Subgroup D, IsOpen (L : Set D) ∧
    ∀ k ∈ L, ∃ hk : ofFinite F G k ∈ H, ∀ x, p (x * ⟨_,hk⟩) = p x
  infinite : ∀ x : H, ∃ φ : InfinitePlotSmoothFunctions F G,
    ∀ (a : I∞) (ha : ofInfinite F G a ∈ H), φ.val a = p (⟨_,ha⟩ * x)

/-- Removing the split central coordinate simultaneously extends all slices.
The extension has the original right finite level. -/
theorem Slices.extension {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    (hG : IsConnectedReductive G) {p : H → ℂ} (h : Slices p) :
    ∃ g : B → ℂ, IsAdelicSmoothFunction F G g ∧ ∀ x : H, g x.val = p x := by
  let T := RestrictionSplitCentre.canonicalTorus F G
  let i := RestrictionSplitCentre.canonicalComponent F G
  have hs := RestrictionSplitCentre.isSplitComponent_canonicalComponent F G
  have hT : IsSplitTorus T.toGrp := hs.1.1.1
  obtain ⟨J, _, ⟨e₀⟩⟩ := hT
  let : Fintype J := Fintype.ofFinite J
  let σ : ULift (Fin (Fintype.card J)) ≃ J := Equiv.ulift.trans (Fintype.equivFin J).symm
  let e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin (Fintype.card J))) :=
    e₀ ≪≫ LocalSplitCell.exponentEquivGroupIso _ (LinearEquiv.funCongrLeft ℤ ℤ σ)
  let := RestrictionSplitCentre.canonical_finiteIndex F G hG
  have hi := RestrictionSplitCentre.canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let r := normOneProjection F G T i hi _ e hs.1.2
  let u := infiniteNormOneProjection F G T i hi e hs.1.2
  have hfix (x : H) : r x.val = x := normOneProjection_normOne F G T i hi _ e hs.1.2 x
  have he (a : I∞) : ofInfinite F G (u a) = (r (ofInfinite F G a)).val := by
    have hf : finite F G (r (ofInfinite F G a)).val = 1 :=
      (finite_normOneProjection F G T i hi e hs.1.2 _).trans (finite_ofInfinite F G a)
    rw [ofInfinite_eq_pair]
    change pair F G (AdelicGroupPoints.infinite F G (r (ofInfinite F G a)).val) 1 = _
    rw [← hf, pair_projections]
  refine ⟨p ∘ r, ⟨h.continuous.comp r.continuous, ?_, ?_⟩, fun x => congrArg p (hfix x)⟩
  · intro b
    obtain ⟨φ,hφ⟩ := h.infinite (r (ofFinite F G b))
    let ψ := plotSmoothNormOneProjection F G T i hi e hs.1.2 hd φ
    have eq : functionInfiniteSlice F G (p ∘ r) b = ψ.val := by
      funext a
      have ha : ofInfinite F G (u a) ∈ H := (he a).symm ▸ (r (ofInfinite F G a)).property
      have hh : (⟨_,ha⟩ : H) = r (ofInfinite F G a) := Subtype.ext (he a)
      have hab : pair F G a b = ofInfinite F G a * ofFinite F G b := by
        rw [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul]
      change p (r (pair F G a b)) = φ.val (u a)
      rw [hab, map_mul, hφ _ ha, hh]
    rw [eq]
    exact ψ.property
  · obtain ⟨L,hL,hk⟩ := h.level
    refine ⟨L,hL,?_⟩
    intro k hkl x
    obtain ⟨hm,hp⟩ := hk k hkl
    change p (r (x * ofFinite F G k)) = p (r x)
    rw [map_mul, show r (ofFinite F G k) = ⟨_,hm⟩ from hfix ⟨_,hm⟩, hp]

/-- Lifting criterion entirely in terms of the central test and its slices. -/
theorem Slices.lift (A : CentralDatum F G) {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    (hG : IsConnectedReductive G) [A.dz.IsHaarMeasure] (hD : IsClosed (domain A.Z : Set B))
    {p : domain A.Z → ℂ} (hp : p ∈ continuousTestSubmodule (A.Z.subgroupOf (domain A.Z))
      (restrictCharacter (center_le_domain A.Z) A.ζ)) (h : Slices (p ∘ ofNormOne A.Z)) :
    ∃ (f : B → ℂ) (hf : IsAdelicTestFunction F G f),
      CentralFibre.project A.Z A.dz A.ζ (raw hf) = p := by
  obtain ⟨_,hg,he⟩ := h.extension hd hG
  exact lift_of_extension A hd hD hp.2.2 hp.2.1 hg he

end Langlands.Stabilization.Ordinary.Spectral.CompactReproduction
