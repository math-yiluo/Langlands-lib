import Langlands.Covering.KazhdanPatterson.KPParabolicReciprocity
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalMaximalJacquet
import Langlands.Representation.Aubert.General.CuspidalQuotientEmbedding

/-! # Irreducible genuine quotients of covered Jacquet modules -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General

attribute [local instance] trivialCoefficientAction

/-- An irreducible genuine Levi quotient of the actual normalized Jacquet module. -/
def IsKPGenuineInducingQuotient {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} (X : KPGenuineSmoothRep.{0,0} σ D.topology ε)
    (τ : KPGenuineLeviSmoothRep.{0,0} σ D.topology ε B) : Prop :=
  letI := D.topology
  τ.obj.IsIrreducible ∧ SmoothRep.IsQuotient τ.obj ((kpNormalizedJacquet σ D hn ε B).obj X).obj

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} (X : KPGenuineSmoothRep.{0,0} σ D.topology ε)

set_option maxHeartbeats 900000 in
/-- Compactness of the flag variety gives finite generation, hence an irreducible quotient
when the Jacquet module is nonzero. The quotient inherits the genuine action. -/
theorem exists_kpGenuineInducingQuotient (hi : letI := D.topology; X.obj.IsIrreducible)
    (hj : letI := D.topology; Nontrivial ((kpNormalizedJacquet σ D hn ε B).obj X).obj) :
    ∃ τ, IsKPGenuineInducingQuotient σ D hn B X τ := by
  let := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let := D.locallyCompactSpace
  let := D.nonarchimedeanGroup
  let T := kpParabolicTriple σ D hn B
  let : CompactSpace (Induction.LeftQuotient T.P) := kpParabolic_compactSpace σ D hn B
  have : X.obj.representation.IsIrreducible := hi
  have hfg : Module.Finite (MonoidAlgebra ℂ σ.Extension) X.obj.representation.asModule := inferInstance
  let J := (kpNormalizedJacquet σ D hn ε B).obj X
  have hJ : Module.Finite (MonoidAlgebra ℂ (leviPreimage B σ)) J.obj.representation.asModule :=
    JacquetFiniteGeneration.finite_of_compactQuotient T.isSemidirectDecomposition T.closed_U X.obj hfg
  obtain ⟨Y, hY, q, hq⟩ := CuspidalEmbedding.exists_irreducible_quotient_of_finite J.obj hJ
  have hg := GenuineSmoothRep.property_of_surjective (leviCoefficientInclusion σ B) ε q hq J.property
  exact ⟨⟨Y, hg⟩, hY, q, hq⟩

/-- First adjunction turns the quotient into an embedding in normalized induction. -/
theorem IsKPGenuineInducingQuotient.embedding (hi : letI := D.topology; X.obj.IsIrreducible)
    {τ : KPGenuineLeviSmoothRep.{0,0} σ D.topology ε B}
    (h : IsKPGenuineInducingQuotient σ D hn B X τ) :
    letI := D.topology
    SmoothRep.IsSubrepresentation X.obj ((kpNormalizedInduction σ D hn ε B).obj τ).obj := by
  let := D.topology
  obtain ⟨hτ, q, hq⟩ := h
  have : X.obj.representation.IsIrreducible := hi
  have : τ.obj.representation.IsIrreducible := hτ
  have : Nontrivial τ.obj := CuspidalSupport.nontrivial_of_isIrreducible τ.obj.representation
  have hq0 : SmoothRep.hom q ≠ 0 := by
    intro he
    obtain ⟨v, hv⟩ := exists_ne (0 : τ.obj)
    obtain ⟨w, hw⟩ := hq v
    rw [he] at hw
    exact hv hw.symm
  let e := kpNormalizedFrobenius σ D hn B ε X τ
  exact ⟨SmoothRep.ofHom (e.symm (SmoothRep.hom q)),
    (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right (e.symm.map_ne_zero_iff.mpr hq0)⟩

/-- The only proper standard parabolic in rank two is the Borel. -/
theorem exists_rankTwo_genuine_torus_quotient
    (G : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (D : LocalSplitData (projection G)) (L : KPGenuineSmoothRep.{0,0} G D.topology ε)
    (hi : letI := D.topology; L.obj.IsIrreducible)
    (hq : letI := D.topology; ¬ IsKPQuasicuspidal G D hn L.obj.representation) :
    ∃ τ, IsKPGenuineInducingQuotient G D hn (BlockShape.singletons 2) L τ := by
  let := D.topology
  apply exists_kpGenuineInducingQuotient G D hn _ L hi
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  apply hq
  apply isKPQuasicuspidal_of_subsingleton_ofPair G D hn ε L
  intro l hl hlr
  have he : l = 1 := by omega
  subst l
  have hb : BlockShape.ofPair 1 (2 - 1) hl (Nat.sub_pos_of_lt hlr) (Nat.add_sub_cancel' hlr.le) =
      BlockShape.singletons 2 := by
    have hs : ![1, 2 - 1] = (fun _ : Fin 2 => (1 : ℕ)) := by funext i; fin_cases i <;> rfl
    simp only [BlockShape.ofPair, BlockShape.singletons, hs]
  rw [hb]
  exact h

end Langlands.KazhdanPatterson
