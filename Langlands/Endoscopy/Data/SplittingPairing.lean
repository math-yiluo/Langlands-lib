import Langlands.Endoscopy.Data.CorootRestriction
import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # The two cohomological pairings of ordinary quasi-split transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Langlands.Endoscopy

open _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u v

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
  [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)
  (aData : splitCharacters F K a.torus → Kˣ)

/-- A splitting class on the preimage torus with the prescribed data on `T`. -/
def TransferFactor.IsSplittingClass (c : TorusH1 F K a.scTorus) : Prop :=
  IsRationalSplitting d ∧
    IsADatum (characterLattice.galoisRepresentation F K a.torus) (rootFinset K a.inclusion) aData ∧
    ∃ aSc : splitCharacters F K a.scTorus → Kˣ,
      (∀ α ∈ rootFinset K a.inclusion, aSc (characterLattice.precompose
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus) α) = aData α) ∧
      IsSplittingInvariant d a.scInclusion aSc c

/-- A product of a pairing and an inverse pairing is evaluation on the quotient class. -/
theorem LocalDuality.hasTorusValue_div_iff (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (κ : fixedDual (torusAction F K T)) (x y : TorusH1 F K T) (v : ℂˣ) :
    HasTorusValue F K T κ (x / y) v ↔
      ∃ u w : ℂˣ, HasTorusValue F K T κ x u ∧ HasTorusValue F K T κ y w⁻¹ ∧ u * w = v := by
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := torusDuality F K T hT
  rw [← he, map_div, div_eq_mul_inv]
  constructor
  · intro h
    exact ⟨_, _, (he _ _ _).mp rfl, (he _ _ _).mp (inv_inv _).symm, h⟩
  · rintro ⟨u, w, hu, hw, h⟩
    rw [(he _ _ _).mpr hu, (he _ _ _).mpr hw, inv_inv, h]

namespace Data.DualTorusEmbedding

open Parameter

variable {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {b : W → ComplexGL L.n} {D : EndoscopicDatum L b}
  (e : DualTorusEmbedding D (a.lattice K)) (hz : ∀ y, e.KillsCenter (a.corootMap K y))
  (q : W →* (K ≃ₐ[F] K)) (hq : DenseRange q)
  (he : ∀ w, e.Realizes w (torusAction F K a.torus (q w)⁻¹).toAddMonoidHom)

/-- The fixed dual point in the splitting factor is the same one as in `Δ_III₁`. -/
theorem isDeltaIValue_iff (v : ℂˣ) :
    IsDeltaIValue F K a d aData e.sT v ↔
      ∃ c : TorusH1 F K a.scTorus, IsSplittingClass F K a d aData c ∧
        HasTorusValue F K a.scTorus (e.fixedScRestriction F K a hz q hq he) c v := by
  constructor
  · rintro ⟨hd, ha, aSc, c, κ, ht, hc, hκ, hv⟩
    have hk : κ = e.fixedScRestriction F K a hz q hq he := Subtype.ext hκ
    exact ⟨c, ⟨hd, ha, aSc, ht, hc⟩, hk ▸ hv⟩
  · rintro ⟨c, ⟨hd, ha, aSc, ht, hc⟩, hv⟩
    exact ⟨hd, ha, aSc, c, _, ht, hc, rfl, hv⟩

include hz hq he in
theorem exists_isDeltaIValue_iff :
    (∃ v, IsDeltaIValue F K a d aData e.sT v) ↔ ∃ c, IsSplittingClass F K a d aData c := by
  constructor
  · rintro ⟨_, hd, ha, aSc, c, _, ht, hc, -⟩
    exact ⟨c, hd, ha, aSc, ht, hc⟩
  · rintro ⟨c, hd, ha, aSc, ht, hc⟩
    exact exists_isDeltaIValue F K a d aData e.sT hd ha aSc ht c hc
      (e.fixedScRestriction F K a hz q hq he) rfl

/-- Combine `Δ_I` and `Δ_III₁` in a single pairing, retaining both class conditions. -/
theorem isDeltaI_mul_isDeltaIIIOne_iff (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F)) (v : ℂˣ) :
    (∃ u w : ℂˣ, IsDeltaIValue F K a d aData e.sT u ∧
      IsDeltaIIIOneValue F K a γG γT e.sT w ∧ u * w = v) ↔
    ∃ x y : TorusH1 F K a.scTorus, IsSplittingClass F K a d aData x ∧
      IsInvariantClass F K a γG γT y ∧
      HasTorusValue F K a.scTorus (e.fixedScRestriction F K a hz q hq he) (x / y) v := by
  have hi := e.isDeltaIValue_iff F K a d aData hz q hq he
  have hj := e.isDeltaIIIOneValue_iff F K a hz q hq he γG γT
  have hdiv := hasTorusValue_div_iff F K a.scTorus a.scPreimage_isTorus
    (e.fixedScRestriction F K a hz q hq he)
  constructor
  · rintro ⟨u, w, hu, hw, h⟩
    obtain ⟨x, hx, hxu⟩ := (hi u).mp hu
    obtain ⟨y, hy, hyw⟩ := (hj w).mp hw
    exact ⟨x, y, hx, hy, (hdiv x y v).mpr ⟨u, w, hxu, hyw, h⟩⟩
  · rintro ⟨x, y, hx, hy, hv⟩
    obtain ⟨u, w, hxu, hyw, h⟩ := (hdiv x y v).mp hv
    exact ⟨u, w, (hi u).mpr ⟨x, hx, hxu⟩, (hj w).mpr ⟨y, hy, hyw⟩, h⟩

end Data.DualTorusEmbedding
end Langlands.Endoscopy
