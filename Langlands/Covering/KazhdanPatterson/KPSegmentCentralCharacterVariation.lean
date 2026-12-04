import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.KPTensorUniqueness
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductTwist
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductCentralCharacter
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Langlands.Covering.KazhdanPatterson.ParabolicInductionTwist
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Classification.SegmentSocleDecreasingHead
import Langlands.Representation.Induction.SplitStagesComparison
import Langlands.Representation.Jacquet.CharacterTwistEquiv

/-! # Determinant-power restrictions of segment constituents -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Classification
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u

section Induction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (D : LocalSplitData (projection σ))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- A twist trivial on the determinant-power subgroup of the cover commutes with normalized
induction of its restriction to the Levi. -/
def kpNormalizedInductionPowerTwistIso
    (χ : letI := D.topology; Induction.SmoothCharacter ℂ σ.Extension)
    (hχ : letI := D.topology; ∀ x ∈ determinantPowerPreimage σ n, χ.toMonoidHom x = 1)
    (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    (((kpNormalizedInduction σ D hn ε B).obj A).obj.twist χ.toMonoidHom χ.isOpen_ker) ≅
      ((kpNormalizedInduction σ D hn ε B).obj
        ((coveredLeviDeterminantPowerTwist B n σ D ε χ hχ).obj A)).obj := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn B
  have hχU (u : σ.Extension) (hu : u ∈ T.U) : χ.toMonoidHom u = 1 := by
    apply hχ
    change GeneralLinear.determinant (projection σ u) ∈ (powMonoidHom (α := Fˣ) n).range
    rw [det_projection_eq_one_of_mem_kpRadical σ D hn B hu]
    exact Subgroup.one_mem _
  exact (trivialRadicalCharacter T).normalizedInductionTwistIso χ hχU A.obj

variable [NeZero n]
  (κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
  (hexp : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (factors : ∀ i : Fin B.length,
    KPGenuineSmoothRep.{u, u} (twistedBlockCocycle B κ H c i) (Dᵢ i).topology ε)
  (hFactors : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    (factors i).obj.IsIrreducible)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hκ : ∀ (i : Fin B.length) (t v : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

local notation "IsProduct" => fun q => IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c q hexp Dᵢ hB factors

include hFactors hskew hrad hσ hκ in
set_option maxHeartbeats 1500000 in
/-- Inductions of metaplectic tensors of the same block factors differ by an ambient twist
trivial on the determinant-power subgroup. -/
theorem exists_kpInducedPowerTwistIso_of_tensor_products
    (ω ω' : Subgroup.center σ.Extension →* ℂˣ)
    (A A' : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hA : IsProduct m ω A) (hA' : IsProduct m' ω' A') :
    letI := D.topology
    ∃ χ : Induction.SmoothCharacter ℂ σ.Extension,
      (∀ x ∈ determinantPowerPreimage σ n, χ.toMonoidHom x = 1) ∧
      Nonempty ((((kpNormalizedInduction σ D hn ε B).obj A).obj.twist
        χ.toMonoidHom χ.isOpen_ker) ≅ ((kpNormalizedInduction σ D hn ε B).obj A').obj) := by
  let : TopologicalSpace σ.Extension := D.topology
  have hA'₀ : IsProduct m ω' A' :=
    (isGenuineMetaplecticTensorProduct_iff_of_comparison B n σ hn D ε κ H c m m' hexp Dᵢ hB
      factors ω' A').mpr hA'
  have hr : 0 < r := hB.trans_le B.length_le
  obtain ⟨χ, hω, hχ⟩ := exists_smoothCharacter_of_tensor_products B n σ hn D ε κ H c m hexp Dᵢ
    hB factors hFactors hr hskew hrad hσ hκ ω ω' A A' hA hA'₀
  let X := (coveredLeviDeterminantPowerTwist B n σ D ε χ hχ).obj A
  have hX : IsProduct m ω' X := IsGenuineMetaplecticTensorProduct.determinantPowerTwist B n σ D ε
    hn κ H c m hexp Dᵢ hB factors ω ω' A χ hχ hω hA
  obtain ⟨e⟩ := nonempty_iso_of_isGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hexp Dᵢ hB
    factors hr hσ hκ hskew hrad hFactors ω' X A' hX hA'₀
  let eI := (ObjectProperty.ι _).mapIso ((kpNormalizedInduction σ D hn ε B).mapIso e)
  exact ⟨χ, hχ, ⟨kpNormalizedInductionPowerTwistIso B σ hn D ε χ hχ A ≪≫ eI⟩⟩

end Induction

private theorem nonempty_restrictEquiv_of_twist {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W} {N : Subgroup G}
    (χ : G →* ℂˣ) (hχ : ∀ x ∈ N, χ x = 1) (e : (twist χ ρ).Equiv ρ') :
    Nonempty (Representation.Equiv (ρ.comp N.subtype) (ρ'.comp N.subtype)) := by
  rw [← Jacquet.twist_comp_subtype χ ρ (show N ≤ χ.ker from hχ)]
  exact ⟨Induction.restrictAlongEquiv N.subtype e⟩

section Segment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "Λ" => Subgroup.subtype (determinantPowerPreimage (G Δ.degree) n)

variable (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
  (htor : ∀ (s : ℕ) (t v : Fin s → Fˣ),
    ((K s).pointwiseMul (determinantTwist H c)) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hFactors : ∀ i : Fin Δ.shape.length,
    letI := (D (Δ.shape.size i)).topology
    (Δ.factors i).obj.IsIrreducible)

include hFactors hskew hrad htor in
set_option maxHeartbeats 1500000 in
/-- For a fixed cuspidal segment, changing the ambient character preserves the determinant-power
restriction of its supplied socle. -/
theorem IsKPSegmentSocle.nonempty_detPowerEquiv
    {ω ω' : Subgroup.center (G Δ.degree).Extension →* ℂˣ}
    {Z Z' : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z)
    (hZ' : IsKPSegmentSocle hn hA K H c D ε Δ ω' Z') :
    letI := (D Δ.degree).topology
    Nonempty (Representation.Equiv (Z.obj.representation.comp Λ) (Z'.obj.representation.comp Λ)) := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  obtain ⟨m, A, h, hZ₀⟩ := hZ
  obtain ⟨m', A', h', hZ₁⟩ := hZ'
  let σ := G Δ.degree
  let X := ((kpNormalizedInduction σ (D Δ.degree) hn ε Δ.shape).obj A).obj
  obtain ⟨χ, hχ, ⟨e⟩⟩ := exists_kpInducedPowerTwistIso_of_tensor_products Δ.shape σ hn (D Δ.degree) ε
    (fun i => K (Δ.shape.size i)) H c m m' hA (fun i => D (Δ.shape.size i)) Δ.length_pos Δ.factors
    hFactors hskew hrad (htor Δ.degree) (fun i => htor (Δ.shape.size i)) ω ω' A A' h h'
  have hZχ := (isIrreducibleSocle_twist_iff χ.toMonoidHom X.representation Z.obj.representation).mpr hZ₀
  have hZχ' := IsIrreducibleSocle.of_equiv (SmoothRep.equivOfIso e) hZχ
  obtain ⟨e₀⟩ := hZχ'.nonempty_socleEquiv
  obtain ⟨e₁⟩ := hZ₁.nonempty_socleEquiv
  exact nonempty_restrictEquiv_of_twist χ.toMonoidHom hχ (e₀.trans e₁.symm)

include hFactors hskew hrad htor in
set_option maxHeartbeats 1500000 in
/-- For a fixed cuspidal segment, changing the ambient character preserves the determinant-power
restriction of its supplied head. -/
theorem IsKPSegmentHead.nonempty_detPowerEquiv
    {ω ω' : Subgroup.center (G Δ.degree).Extension →* ℂˣ}
    {L L' : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L)
    (hL' : IsKPSegmentHead hn hA K H c D ε Δ ω' L') :
    letI := (D Δ.degree).topology
    Nonempty (Representation.Equiv (L.obj.representation.comp Λ) (L'.obj.representation.comp Λ)) := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  obtain ⟨m, A, h, hL₀⟩ := hL
  obtain ⟨m', A', h', hL₁⟩ := hL'
  let σ := G Δ.degree
  let X := ((kpNormalizedInduction σ (D Δ.degree) hn ε Δ.shape).obj A).obj
  obtain ⟨χ, hχ, ⟨e⟩⟩ := exists_kpInducedPowerTwistIso_of_tensor_products Δ.shape σ hn (D Δ.degree) ε
    (fun i => K (Δ.shape.size i)) H c m m' hA (fun i => D (Δ.shape.size i)) Δ.length_pos Δ.factors
    hFactors hskew hrad (htor Δ.degree) (fun i => htor (Δ.shape.size i)) ω ω' A A' h h'
  have hLχ := (isIrreducibleHead_twist_iff χ.toMonoidHom X.representation L.obj.representation).mpr hL₀
  have hLχ' := IsIrreducibleHead.of_equiv (SmoothRep.equivOfIso e) hLχ
  obtain ⟨e₀⟩ := hLχ'.nonempty_headEquiv
  obtain ⟨e₁⟩ := hL₁.nonempty_headEquiv
  exact nonempty_restrictEquiv_of_twist χ.toMonoidHom hχ (e₀.symm.trans e₁)

end Segment

end Langlands.KazhdanPatterson
