import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductUnitarity
import Langlands.Representation.Smooth.Schur.Proof

/-! # The finite-index coinduction of the determinant-power tensor -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open FiniteRepresentation.Induction (Cosets)

attribute [local instance] trivialCoefficientAction Subgroup.fintypeQuotientOfFiniteIndex

universe u v

variable {F A : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup A] {r : ℕ}

/-- Algebraic finite-index coinduction of a genuine smooth representation from
the determinant-power Levi, with its genuine smooth structure. -/
def coveredLeviPowerCoinduction
    (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
    (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A) :
    letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{u, u, v} (coveredLeviPowerCoefficientInclusion B e σ) ε →
      GenuineSmoothRep.{u, u, max u v} (leviPreimageCoefficientInclusion B σ) ε := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro X
  let N := coveredLeviPowerSubgroup B e σ
  letI : N.FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B e σ he
  let ρ := X.obj.representation
  let U := coveredLeviPowerOpenSubgroup B e σ he D
  refine ⟨SmoothRep.of (ρ.coind N.subtype)
    (BushnellKutzko.isSmooth_coind_of_finiteIndex ρ U.isOpen X.obj.isSmooth), ?_⟩
  intro a f
  have hz : (leviPreimageCoefficientInclusion B σ a).val ∈ Subgroup.center σ.Extension :=
    σ.inl_mem_center a
  have hc : leviPreimageCoefficientInclusion B σ a ∈ Subgroup.center (leviPreimage B σ) :=
    Subgroup.mem_center_iff.mpr fun x => Subtype.ext (Subgroup.mem_center_iff.mp hz x.val)
  exact coind_apply_eq_smul_of_center N ρ (coveredLeviPowerCoefficientInclusion B e σ a) hc _
    (fun v => X.property a v) f

variable (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)

local notation "L" => leviPreimage B σ
local notation "N" => coveredLeviPowerSubgroup B e σ
local notation "iL" => leviPreimageCoefficientInclusion B σ
local notation "iN" => coveredLeviPowerCoefficientInclusion B e σ

/-- The determinant-power coinduction is admissible and unitary whenever the
power-subgroup datum is admissible and unitary. -/
theorem coveredLeviPowerCoinduction_admissible_and_isUnitarizable :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ X : GenuineSmoothRep.{u, u, v} iN ε, (X).obj.IsAdmissible → IsUnitarizable (X).obj.representation →
      let C := coveredLeviPowerCoinduction B e σ he D ε X
      C.obj.IsAdmissible ∧ IsUnitarizable C.obj.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro X hA hU
  let U := coveredLeviPowerOpenSubgroup B e σ he D
  let : U.toSubgroup.FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B e σ he
  obtain ⟨b⟩ := hU
  exact ⟨isAdmissible_coind_of_finiteIndex U _ hA,
    ⟨finiteIndexCoinductionPositiveForm U.toSubgroup b⟩⟩

variable (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id A) (B.leviEmbedding F))
  (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length, letI := (Dᵢ i).topology;
    GenuineSmoothRep.{u, u, u} (inl (twistedBlockCocycle B κ H c i)) ε)

local notation "X" => coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π
local notation "C" => coveredLeviPowerCoinduction B e σ he D ε X

/-- Any admissible irreducible genuine quotient of the finite-index coinduction
of the power tensor realizes the metaplectic tensor product for the ambient
central character it carries. -/
theorem IsGenuineMetaplecticTensorProduct.of_powerCoinduction_quotient :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (τ : GenuineSmoothRep.{u, u, u} iL ε), τ.obj.IsAdmissible → τ.obj.IsIrreducible →
      ∀ (q : (C).obj ⟶ τ.obj), Function.Surjective (SmoothRep.hom q) →
        ∃ ω, IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro τ ha hi q hq
  let : (N).FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B e σ he
  obtain ⟨χ, hχ, _⟩ := admissibleSchur_centralCharacter τ.obj.representation ha hi
  let centerMap : Subgroup.center σ.Extension →* Subgroup.center L :=
    (Subgroup.inclusion (center_le_leviPreimage B σ)).codRestrict _ (fun z =>
      Subgroup.mem_center_iff.mpr fun x => Subtype.ext (Subgroup.mem_center_iff.mp z.property x.val))
  let ω := χ.comp centerMap
  let ρ := (X).obj.representation
  let Q : (ρ.coind (N).subtype).IntertwiningMap τ.obj.representation := SmoothRep.hom q
  have hnon : ∃ v, Q (Clifford.extendByZero N ρ v) ≠ 0 := by
    classical
    by_contra! h
    have hzero (x : Representation.coindV (N).subtype ρ) : Q x = 0 := by
      rw [← Clifford.sum_coind_extendByZero x, map_sum]
      apply Finset.sum_eq_zero
      intro y _
      rw [Q.isIntertwining, h, map_zero]
    let := hi
    have : Nontrivial τ.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) τ.obj.representation.asModule
    obtain ⟨v, hv⟩ := exists_ne (0 : τ.obj)
    obtain ⟨x, hqx⟩ := hq v
    exact hv (hqx.symm.trans (hzero x))
  obtain ⟨x, hx⟩ := hnon
  let f := (Clifford.restrictIntertwining (N).subtype Q).comp (Clifford.extendByZeroIntertwining (H := N) (θ := ρ))
  exact ⟨ω, hi, fun z v => hχ.2 (centerMap z) v, ⟨SmoothRep.ofHom f, x, hx⟩⟩

end Langlands.KazhdanPatterson
