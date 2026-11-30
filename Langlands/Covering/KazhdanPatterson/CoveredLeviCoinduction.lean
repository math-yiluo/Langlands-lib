import Langlands.Covering.KazhdanPatterson.CoinductionIrreducible
import Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension
import Langlands.BushnellKutzko.CoinductionAtFiniteIndex
import Langlands.Representation.CommutatorTwistModel

/-! # Coinduction of genuine representations to the covered Levi subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Representation
open NormalizedTwoCocycle.Extension (inl projection)
open scoped commutatorElement

universe uF uA uG uV

attribute [local instance] trivialCoefficientAction

section Generic

variable {A : Type uA} [CommGroup A] {G : Type uG} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (H : Subgroup G) [H.FiniteIndex] (hH : IsOpen (H : Set G))
  (ι : A →* G) (hι : ∀ a, ι a ∈ H) (hcen : ∀ a, ι a ∈ Subgroup.center G)
  (ε : FaithfulCoefficientCharacter A)

include hH hcen in
/-- The coinduction to `G` of a genuine smooth representation of an open subgroup `H` of finite
index containing the central coefficients, as a genuine smooth representation of `G`. -/
def genuineCoinduction (τ : GenuineSmoothRep.{uA, uG, uV} (ι.codRestrict H hι) ε) :
    GenuineSmoothRep.{uA, uG, max uG uV} ι ε :=
  ⟨SmoothRep.of (τ.obj.representation.coind H.subtype)
      (BushnellKutzko.isSmooth_coind_of_finiteIndex _ hH τ.obj.isSmooth),
    fun a f => by
      apply Subtype.ext
      funext y
      change f.1 (y * ι a) = (ε.val a : ℂ) • f.1 y
      rw [Subgroup.mem_center_iff.mp (hcen a) y]
      have hf := f.2 (ι.codRestrict H hι a) y
      change f.1 (ι a * y) = τ.obj.representation (ι.codRestrict H hι a) (f.1 y) at hf
      rw [hf]
      exact τ.property a (f.1 y)⟩

/-- The genuine coinduction acts by right translation. -/
theorem genuineCoinduction_apply (τ : GenuineSmoothRep.{uA, uG, uV} (ι.codRestrict H hι) ε)
    (g : G) (f : coindV H.subtype τ.obj.representation) (y : G) :
    ((genuineCoinduction H hH ι hι hcen ε τ).obj.representation g f).1 y = f.1 (y * g) := rfl

/-- **Mackey's criterion** for the genuine coinduction from a normal open subgroup of finite
index: it is irreducible when `τ` is irreducible on a nonzero space and no conjugate of `τ` by an
element outside `H` has a nonzero intertwining map to `τ`. -/
theorem isIrreducible_genuineCoinduction [H.Normal]
    (τ : GenuineSmoothRep.{uA, uG, uV} (ι.codRestrict H hι) ε) [Nontrivial τ.obj]
    (hτ : τ.obj.representation.IsIrreducible)
    (hd : Clifford.ConjugatesDisjoint H H le_rfl τ.obj.representation τ.obj.representation) :
    (genuineCoinduction H hH ι hι hcen ε τ).obj.representation.IsIrreducible :=
  isIrreducible_coind_of_conjugatesDisjoint hτ hd

end Generic

section CoveredLevi

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : GeneralLinear.BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- A subgroup of the covered Levi containing its determinant-power subgroup is normal, because
every commutator lies in the determinant-power subgroup. -/
theorem normal_of_coveredLeviPowerSubgroup_le {K : Subgroup (leviPreimage B σ)}
    (hK : coveredLeviPowerSubgroup B e σ ≤ K) : K.Normal :=
  CommutatorTwistModel.normal_of_commutator_mem K fun g k => by
    rw [← commutatorElement_def]
    exact hK (commutatorElement_mem_coveredLeviPowerSubgroup B e σ g k)

/-- The coefficients of the cover are central in the covered Levi. -/
theorem leviPreimageCoefficientInclusion_mem_center (a : A) :
    leviPreimageCoefficientInclusion B σ a ∈ Subgroup.center (leviPreimage B σ) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp (σ.inl_mem_center a) (g : σ.Extension))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (K : Subgroup (leviPreimage B σ)) (hK : coveredLeviPowerSubgroup B e σ ≤ K)

include he hK in
/-- A subgroup of the covered Levi containing its determinant-power subgroup has finite index. -/
theorem finiteIndex_of_coveredLeviPowerSubgroup_le : K.FiniteIndex := by
  let : (coveredLeviPowerSubgroup B e σ).FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B e σ he
  exact Subgroup.finiteIndex_of_le hK

include he hK in
/-- A subgroup of the covered Levi containing its determinant-power subgroup is open in the local
topology. -/
theorem isOpen_of_coveredLeviPowerSubgroup_le :
    letI : TopologicalSpace σ.Extension := D.topology
    IsOpen (K : Set (leviPreimage B σ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact Subgroup.isOpen_mono hK (coveredLeviPowerOpenSubgroup B e σ he D).isOpen

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hK in
/-- The coefficients lie in every subgroup containing the determinant-power subgroup. -/
theorem leviPreimageCoefficientInclusion_mem_of_le (a : A) :
    leviPreimageCoefficientInclusion B σ a ∈ K :=
  hK (leviPreimageCoefficientInclusion_mem_coveredLeviPowerSubgroup B e σ a)

/-- The induction step of Mezo's metaplectic tensor product: for a subgroup `K` of the covered
Levi containing its determinant-power subgroup and a genuine smooth representation `τ` of `K`,
the genuine smooth representation of the covered Levi coinduced from `τ`. -/
def coveredLeviCoinduction :
    letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} ((leviPreimageCoefficientInclusion B σ).codRestrict K
      (leviPreimageCoefficientInclusion_mem_of_le B e σ K hK)) ε →
    GenuineSmoothRep.{uA, max uF uA, max uF uA uV} (leviPreimageCoefficientInclusion B σ) ε := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : K.FiniteIndex := finiteIndex_of_coveredLeviPowerSubgroup_le B e σ he K hK
  exact genuineCoinduction K (isOpen_of_coveredLeviPowerSubgroup_le B e σ he D K hK)
    (leviPreimageCoefficientInclusion B σ) (leviPreimageCoefficientInclusion_mem_of_le B e σ K hK)
    (leviPreimageCoefficientInclusion_mem_center B σ) ε

/-- Mackey's criterion for the coinduction to the covered Levi: it is irreducible when `τ` is
irreducible on a nonzero space and no conjugate of `τ` by an element of the covered Levi outside
`K` has a nonzero intertwining map to `τ`. -/
theorem isIrreducible_coveredLeviCoinduction :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : K.Normal := normal_of_coveredLeviPowerSubgroup_le B e σ hK
    ∀ (τ : GenuineSmoothRep.{uA, max uF uA, uV} ((leviPreimageCoefficientInclusion B σ).codRestrict K
      (leviPreimageCoefficientInclusion_mem_of_le B e σ K hK)) ε) [Nontrivial τ.obj],
      τ.obj.representation.IsIrreducible →
      Clifford.ConjugatesDisjoint K K le_rfl τ.obj.representation τ.obj.representation →
      (coveredLeviCoinduction B e σ he D ε K hK τ).obj.representation.IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  let : K.Normal := normal_of_coveredLeviPowerSubgroup_le B e σ hK
  intro τ _ hτ hd
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : K.FiniteIndex := finiteIndex_of_coveredLeviPowerSubgroup_le B e σ he K hK
  exact isIrreducible_genuineCoinduction K _ _ _ _ ε τ hτ hd

end CoveredLevi

end Langlands.KazhdanPatterson
