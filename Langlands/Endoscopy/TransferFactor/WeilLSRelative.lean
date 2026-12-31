import Langlands.Endoscopy.TransferFactor.WeilLSProjection
import Langlands.Endoscopy.TransferFactor.WeilInnerDual
import Langlands.Endoscopy.TransferFactor.WeilLSCoordinates

/-! # The relative character along the connected centralizer -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Multiplicative
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Cover Langlands.Endoscopy.Rigid
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.LS

universe u

open Langlands.Endoscopy.TransferFactor.Weil.Inner

section Choice
variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}
  {D : StandardEndoscopicDatum L} {q : W →* (K ≃ₐ[F] K)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+
    cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.untwisted.n} {s₀ sH : W → ComplexGL L.untwisted.n}
  {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
  {c : QuasiSplitChoice F K L.untwisted G H}

/-- A continuous system of fixed torus coordinates for the multiplier. -/
structure Coordinates (D : StandardEndoscopicDatum L) (c : QuasiSplitChoice F K L.untwisted G H)
    (t : extensionCentralizerComponent D → Multiplicative (Ylat F K c.torus) →* ℂˣ) : Prop where
  image : ∀ z, c.dualTorus (t z) = z.val
  fixed : ∀ z, t z ∈ fixedDual (torusAction F K c.torus)
  continuous : ∀ m, Continuous fun z => t z (ofAdd m)
  one : ∀ z, z.val = 1 → t z = 1

theorem pairing_mul {U : CommGroupScheme (Spec (CommRingCat.of F))} (hU : IsTorus U.toGrp)
    {χ₁ κ : fixedDual (torusAction F K U)} (hχ₁ : component _ χ₁ = 1)
    {a : TorusH1 F K U} {v : ℂˣ} (h : HasTorusValue F K U κ a v) :
    HasTorusValue F K U (χ₁ * κ) a v := by
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := torusDuality F K U hU
  apply (he _ _ _).mp
  rw [map_mul, hχ₁, one_mul]
  exact (he _ _ _).mpr h

variable [CharZero F] {γH' : affinePoints H (CommAlgCat.of F F)}
  {c' : QuasiSplitChoice F K L.untwisted G H}
  {U : CommGroupScheme (Spec (CommRingCat.of F))}
  {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
  {t : extensionCentralizerComponent D → Multiplicative (Ylat F K c.torus) →* ℂˣ}
  {t' : extensionCentralizerComponent D → Multiplicative (Ylat F K c'.torus) →* ℂˣ}

local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- In the quotient, both restrictions extend to one character in the
identity component. Its value on the saturated difference lattice is one. -/
theorem quotient_multiplier
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' c'.imageInG c')
    (hq : IsInvariantQuotient F K (sc a₀ c).scInclusion (sc a₀ c').scInclusion l r)
    (ht : Coordinates D c t) (ht' : Coordinates D c' t') (z : extensionCentralizerComponent D)
    {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {e' : dG.toSplitPinning.torus ≅ (B).obj c'.torus}
    {hH hH' : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {eH' : dH.toSplitPinning.torus ≅ (B).obj c'.torusH}
    (φ : (sc a₀ c).scLattice K →+ (sc a₀ c').scLattice K)
    (he : IsConjugatingIso dG c.inclusion h e) (he' : IsConjugatingIso dG c'.inclusion h' e')
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heH' : IsConjugatingIso dH c'.inclusionH hH' eH')
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (B).map c'.embedding = ℓ y ≫ e'.hom)
    (hφ : ∀ ν, (sc a₀ c').corootMap K (φ ν) = (sc a₀ c).corootMap K ν ≫ e.inv ≫ e'.hom) :
    ∃ χ₁ : fixedDual (torusAction F K U), component _ χ₁ = 1 ∧
      (∀ ν, χ₁.val (ofAdd (latticeMap l ν)) = t z (ofAdd ((sc a₀ c).corootMap K ν))) ∧
      (∀ ν', χ₁.val (ofAdd (latticeMap r ν')) = t' z (ofAdd ((sc a₀ c').corootMap K ν'))) ∧
      ∀ m ν (n : ℤ), n ≠ 0 → n • m = latticeMap r (φ ν) - latticeMap l ν →
        χ₁.val (ofAdd m) = 1 := by
  obtain ⟨x, hx⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG c.inclusion c.isMaximal
    c'.inclusion c'.isMaximal he he' φ hφ
  obtain ⟨p, hl, hr, hs⟩ := projection a₀ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
    l r hq φ x hx
  let χ := fun w => (scRestriction F K (sc a₀ c') (t' w)).comp
    p.toAddMonoidHom.toMultiplicative
  have hright (w) (ν' : (sc a₀ c').scLattice K) :
      χ w (ofAdd (latticeMap r ν')) = t' w (ofAdd ((sc a₀ c').corootMap K ν')) := by
    change t' w (ofAdd ((sc a₀ c').corootMap K (p (latticeMap r ν')))) = _
    rw [hr]
  have hleft (w) (ν : (sc a₀ c).scLattice K) :
      χ w (ofAdd (latticeMap l ν)) = t w (ofAdd ((sc a₀ c).corootMap K ν)) := by
    change t' w (ofAdd ((sc a₀ c').corootMap K (p (latticeMap l ν)))) = _
    obtain ⟨y, hy⟩ := surjective_pinned hd ((sc a₀ c).corootMap K ν ≫ e.inv)
    have hy' : (sc a₀ c).corootMap K ν = ℓ y ≫ e.hom := by
      rw [hy, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    obtain ⟨_, -, -, -, -, -, hL⟩ := hd.dualH
    have hcomp := hL.1.injective ((pinned hd hc' (ht'.image w) heH').trans
      (pinned hd hc (ht.image w) heH).symm)
    rw [hl, hφ, hy', Category.assoc, Iso.hom_inv_id_assoc, ← hℓ, ← hℓ']
    exact DFunLike.congr_fun hcomp (ofAdd y)
  let := preconnected D
  let o : extensionCentralizerComponent D := ⟨1, one_mem D⟩
  have h₀ : χ o = 1 := by
    dsimp [χ]
    rw [ht'.one o rfl]
    rfl
  have hcont (m) : Continuous fun w => χ w (ofAdd m) :=
    ht'.continuous ((sc a₀ c').corootMap K (p m))
  -- The projection is geometric. Deduce fixedness from both restrictions and continuity.
  have hf : ∀ w, χ w ∈ fixedDual (torusAction F K U) := by
    apply quotient_fixed (sc a₀ c).scPreimage_isTorus (sc a₀ c').scPreimage_isTorus hq.isTorus
      l r hq.onto χ hcont o h₀
    · intro w σ y
      exact (hleft w _).trans ((sc_fixed (sc a₀ c) _ (ht.fixed w) σ y).trans (hleft w y).symm)
    · intro w σ y
      exact (hright w _).trans ((sc_fixed (sc a₀ c') _ (ht'.fixed w) σ y).trans (hright w y).symm)
  refine ⟨⟨χ z, hf z⟩, neutral _ χ hf hcont o z h₀, hleft z, hright z, ?_⟩
  intro m ν n hn hm
  change t' z (ofAdd ((sc a₀ c').corootMap K (p m))) = 1
  rw [hs m ν n hn hm, map_zero, ofAdd_zero, map_one]

/-- Transport the entire predicate of relative pairing values, so that
the choice of a value from this predicate also agrees. -/
theorem relative_values
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' c'.imageInG c')
    (hq : IsInvariantQuotient F K (sc a₀ c).scInclusion (sc a₀ c').scInclusion l r)
    (ht : Coordinates D c t) (ht' : Coordinates D c' t') (z : extensionCentralizerComponent D)
    {G' : GroupScheme (Spec (CommRingCat.of F))}
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K))
    (g g' : affinePoints G' (CommAlgCat.of F F)) :
    IsDeltaIIIOneRelValue a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
      c.inclusionH c'.inclusionH c.embedding c'.embedding l r ψ u g g' c.image c'.image
        (t z * c.sT) (t' z * c'.sT) =
    IsDeltaIIIOneRelValue a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
      c.inclusionH c'.inclusionH c.embedding c'.embedding l r ψ u g g' c.image c'.image
        c.sT c'.sT := by
  funext w
  apply propext
  constructor <;>
    rintro ⟨a, κ, ha, ⟨b, b', e, e', d, d', f, f', φ, hb, hb', hd₁, hd₂, hf, hf', hφ,
      hl, hr, hsat⟩, hv⟩ <;>
    obtain ⟨χ₁, hcomp, hl₁, hr₁, hs₁⟩ := quotient_multiplier hd hc hc' hq ht ht' z
      φ hb hb' hd₁ hd₂ hf hf' hφ
  · refine ⟨a, χ₁⁻¹ * κ, ha, ⟨b, b', e, e', d, d', f, f', φ, hb, hb', hd₁, hd₂, hf, hf', hφ,
      ?_, ?_, ?_⟩, pairing_mul hq.isTorus (by rw [map_inv, hcomp, inv_one]) hv⟩
    · intro ν
      exact (congrArg₂ (fun x y : ℂˣ => x⁻¹ * y) (hl₁ ν) (hl ν)).trans (inv_mul_cancel_left _ _)
    · intro ν
      exact (congrArg₂ (fun x y : ℂˣ => x⁻¹ * y) (hr₁ ν) (hr ν)).trans (inv_mul_cancel_left _ _)
    · intro m ν n hn hm
      exact (congrArg₂ (fun x y : ℂˣ => x⁻¹ * y) (hs₁ m ν n hn hm) (hsat m ν n hn hm)).trans
        (by simp)
  · refine ⟨a, χ₁ * κ, ha, ⟨b, b', e, e', d, d', f, f', φ, hb, hb', hd₁, hd₂, hf, hf', hφ,
      ?_, ?_, ?_⟩, pairing_mul hq.isTorus hcomp hv⟩
    · exact fun ν => congrArg₂ (· * ·) (hl₁ ν) (hl ν)
    · exact fun ν => congrArg₂ (· * ·) (hr₁ ν) (hr ν)
    · exact fun m ν n hn hm =>
        (congrArg₂ (· * ·) (hs₁ m ν n hn hm) (hsat m ν n hn hm)).trans (one_mul _)

end Choice

end Langlands.Endoscopy.TransferFactor.Weil.LS
