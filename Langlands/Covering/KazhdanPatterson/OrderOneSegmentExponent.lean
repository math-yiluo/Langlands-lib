import Langlands.Covering.KazhdanPatterson.OrderOneSegmentCuspidal
import Langlands.Covering.KazhdanPatterson.OrderOneSegmentStatement
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons
import Langlands.AllFieldBZ.Representation.Classification.AdjacentSupercuspidalProductReducibilityProof

/-! # The reducibility exponent of a degree-one cuspidal segment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear Classification
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The packaged carrier of `F` carries the ambient topology. -/
local instance : TopologicalSpace (AllFieldBZ.LocalFieldPackage.ofField F).Carrier :=
  (orderOneLinearData F).topology

variable {hn : ((1 : ℕ) : F) ≠ 0} {hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity 1 F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity 1 F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F)}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

/-- The ordinary supercuspidal representation obtained by projection transport of an
irreducible quasicuspidal representation `ρ` of the degree-one cover of `GL_r(F)`. -/
def orderOneBaseTransport {r : ℕ} (ρ : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hi : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ.obj.representation) :
    SupercuspidalRep.{u, u} (F := F) (n := r) :=
  orderOneSupercuspidal (G r) (D r) ε hn ρ hi hq

/-- The real-power twist `ρ ν ^ s` of `ρ`. -/
def orderOneBaseTwist {r : ℕ} (ρ : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε) (s : ℝ) :
    KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε :=
  letI := (D r).topology
  (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
    (projection_inl (G r)) ε s).obj ρ

/-- Every real-power twist of an irreducible `ρ` is irreducible. -/
theorem orderOneBaseTwist_isIrreducible {r : ℕ}
    (ρ : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hi : letI := (D r).topology; ρ.obj.IsIrreducible)
    (s : ℝ) :
    letI := (D r).topology
    (orderOneBaseTwist ρ s).obj.IsIrreducible := by
  let := (D r).topology
  exact (kpRealPowerTwist_isIrreducible_iff (inl (G r)) (projection (G r))
    (D r).continuous_projection (projection_inl (G r)) ε s ρ).2 hi

/-- The twist `A ν` of the transported representation `A` of `ρ`. -/
def orderOneBaseTransportNext {r : ℕ} (ρ : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hi : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ.obj.representation) :
    SupercuspidalRep.{u, u} (F := F) (n := r) :=
  orderOneLinearCuspidalTwist 1 (orderOneBaseTransport ρ hi hq)

/-- The pair `(ρ, ρ ν)` on the two equal blocks of the shape `(r, r)`. -/
def orderOneBasePair {r : ℕ} (hr : 0 < r)
    (ρ : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε) :=
  twoBlocksFamily (T := fun s => KPGenuineSmoothRep.{u, u} (G s) (D s).topology ε)
    hr hr ρ (orderOneBaseTwist ρ 1)

/-- Both members of the pair `(ρ, ρ ν)` are irreducible when `ρ` is. -/
theorem orderOneBasePair_isIrreducible {r : ℕ} (hr : 0 < r)
    (ρ : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hi : letI := (D r).topology; ρ.obj.IsIrreducible)
    (i : Fin (Shahidi.twoBlocks r r hr hr).length) :
    letI := (D ((Shahidi.twoBlocks r r hr hr).size i)).topology
    (orderOneBasePair hr ρ i).obj.IsIrreducible := by
  revert i
  exact Fin.cases hi (Fin.cases (orderOneBaseTwist_isIrreducible ρ hi 1) finZeroElim)

set_option backward.isDefEq.respectTransparency.types false in
/-- Projection transport carries the pair `(ρ, ρ ν)` to the ordinary pair `(A, A ν)`,
where `A` is the transported representation of `ρ`. -/
def orderOneBasePairIso {r : ℕ} (hr : 0 < r)
    (ρ : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hi : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ.obj.representation) :
    (fun i : Fin (Shahidi.twoBlocks r r hr hr).length =>
      (orderOneToLinear (G ((Shahidi.twoBlocks r r hr hr).size i))
        (D ((Shahidi.twoBlocks r r hr hr).size i)) ε).obj (orderOneBasePair hr ρ i)) ≅
      twoBlockFactors hr hr (orderOneBaseTransport ρ hi hq).obj
        (orderOneBaseTransportNext ρ hi hq).obj :=
  Pi.isoMk (Fin.cases (Iso.refl _)
    (Fin.cases (orderOneRealTwistIso (G r) (D r) ε 1 ρ) finZeroElim))

set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary product of the transported pair `(ρ, ρ ν)` is reducible. -/
theorem orderOneBasePair_linear_not_isIrreducible {r : ℕ} (hr : 0 < r)
    (ρ : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hi : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ.obj.representation) :
    ¬ (((orderOneLinearData F).normalizedProductInductionFunctor
        (Shahidi.twoBlocks r r hr hr)).obj
      (fun i => (orderOneToLinear (G ((Shahidi.twoBlocks r r hr hr).size i))
        (D ((Shahidi.twoBlocks r r hr hr).size i)) ε).obj
          (orderOneBasePair hr ρ i))).IsIrreducible := by
  intro h
  exact AllFieldBZ.Classification.twoBlockAdjacentProduct_not_isIrreducible
    (AllFieldBZ.LocalFieldPackage.ofField F) (orderOneLinearData F) r hr
    (orderOneBaseTransport (F := F) ρ hi hq) (orderOneBaseTransportNext (F := F) ρ hi hq)
    (Or.inl rfl)
    (SmoothRep.isIrreducible_of_iso (((orderOneLinearData F).normalizedProductInductionFunctor
      (Shahidi.twoBlocks r r hr hr)).mapIso (orderOneBasePairIso hr ρ hi hq)) h)

set_option backward.isDefEq.respectTransparency.types false in
/-- In degree one, projection transport carries the normalized induction of a metaplectic
tensor product of irreducible blocks `π i` to the ordinary normalized product of the
transported blocks. -/
theorem orderOneInduction_iso_product {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity 1 F)) (BlockShape.leviEmbedding B F))
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε)
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B 1 (G r) hn (D r) ε (fun i => K (B.size i)) H c m hA
      (fun i => D (B.size i)) hB π ω τ) :
    Nonempty ((orderOneToLinear (G r) (D r) ε).obj
        ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ) ≅
      ((orderOneLinearData F).normalizedProductInductionFunctor B).obj
        (fun i => (orderOneToLinear (G (B.size i)) (D (B.size i)) ε).obj (π i))) := by
  obtain ⟨j₀⟩ := orderOneLeviTensor_iso B (G r) (D r) ε hn hA (fun i => K (B.size i)) H c m
    (fun i => D (B.size i)) hB π hirr ω τ hτ
  obtain ⟨i⟩ := (orderOneParabolicFunctors.{u, u} F r (G r) (D r) ε B).1
  exact ⟨i.app τ ≪≫ ((orderOneLinearData F).normalizedParabolicInductionFunctor B).mapIso j₀⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- In degree one, if the normalized induction of a metaplectic tensor product of
irreducible blocks `π i` is irreducible, then so is the ordinary ordered product of the
transported blocks. -/
theorem orderOneInduction_isIrreducible_product {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity 1 F)) (BlockShape.leviEmbedding B F))
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε)
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B 1 (G r) hn (D r) ε (fun i => K (B.size i)) H c m hA
      (fun i => D (B.size i)) hB π ω τ)
    (h : letI := (D r).topology
      ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ).obj.IsIrreducible) :
    (((orderOneLinearData F).normalizedProductInductionFunctor B).obj
      (fun i => (orderOneToLinear (G (B.size i)) (D (B.size i)) ε).obj (π i))).IsIrreducible := by
  obtain ⟨j⟩ := orderOneInduction_iso_product B hB m π hirr ω τ hτ
  exact SmoothRep.isIrreducible_of_iso j ((orderOneToLinear_isIrreducible_iff (G r) (D r) ε _).2 h)

set_option backward.isDefEq.respectTransparency.types false in
/-- In degree one, the reducibility exponent of an irreducible quasicuspidal `ρ` is `1`:
the covered induction from `(ρ, ρ ν)` is reducible, since its projection transport is the
reducible ordinary product of the transported pair. -/
theorem orderOneReducibilityExponent_eq_one {r : ℕ} (hr : 0 < r)
    (ρ : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hi : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ.obj.representation)
    (s₀ : ℝ) (hexp : IsKPReducibilityExponent hn hA K H c D ε hr ρ s₀) : s₀ = 1 := by
  obtain ⟨m, τ, ω, ht⟩ := exists_orderOneMetaplecticTensor (Shahidi.twoBlocks r r hr hr)
    (G (r + r)) (D (r + r)) ε hn hA (fun i => K ((Shahidi.twoBlocks r r hr hr).size i)) H c
    (fun i => D ((Shahidi.twoBlocks r r hr hr).size i)) Nat.zero_lt_two (orderOneBasePair hr ρ)
    (orderOneBasePair_isIrreducible hr ρ hi)
  rcases (hexp.2 m 1 ω τ ht).1 (fun h => orderOneBasePair_linear_not_isIrreducible hr ρ hi hq
      (orderOneInduction_isIrreducible_product (Shahidi.twoBlocks r r hr hr) Nat.zero_lt_two m
        (orderOneBasePair hr ρ) (orderOneBasePair_isIrreducible hr ρ hi) ω τ ht h)) with h | h
  · exact h.symm
  · linarith [hexp.1]

/-- In degree one the reducibility exponent of a cuspidal segment is `1`. -/
theorem orderOneSegment_exponent (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.val.exponent = 1 :=
  orderOneReducibilityExponent_eq_one _ Δ.val.base Δ.property.1.1 Δ.property.1.2 _ Δ.property.2

end Langlands.KazhdanPatterson
