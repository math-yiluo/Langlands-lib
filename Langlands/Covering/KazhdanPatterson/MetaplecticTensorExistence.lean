import Langlands.Covering.KazhdanPatterson.MaximalExtension
import Langlands.Covering.KazhdanPatterson.CoveredLeviCoinduction

/-! # Existence of an irreducible genuine coinduction from a maximal extension -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Representation
open scoped commutatorElement

universe uF uA uG uV

attribute [local instance] trivialCoefficientAction

/-- Every intertwining map from `ρ` to itself is a scalar multiple of the identity (the conclusion
of Schur's lemma, assumed as a hypothesis for representations of arbitrary dimension). -/
def HasScalarSelfIntertwiners {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ f : ρ.IntertwiningMap ρ, ∃ c : ℂ, f = c • IntertwiningMap.id ρ

section Generic

variable {A : Type uA} [CommGroup A] {G : Type uG} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hN : IsOpen (N : Set G))
  (hcomm : ∀ x y : G, ⁅x, y⁆ ∈ N)
  (ι : A →* G) (hι : ∀ a, ι a ∈ N) (hcen : ∀ a, ι a ∈ Subgroup.center G)
  (ε : FaithfulCoefficientCharacter A)

include hN hcomm hcen in
/-- From an irreducible genuine smooth representation `ρ` of an open normal subgroup `N` of finite
index containing every commutator and the central coefficients, whose self-intertwiners are
scalar, there are a subgroup `K ⊇ N` and an irreducible genuine smooth extension of `ρ` to `K`
on the same space whose genuine coinduction to `G` is irreducible. -/
theorem exists_irreducible_genuineCoinduction
    (ρ : GenuineSmoothRep.{uA, uG, uV} (ι.codRestrict N hι) ε) [Nontrivial ρ.obj]
    (hρ : ρ.obj.representation.IsIrreducible)
    (hS : HasScalarSelfIntertwiners ρ.obj.representation) :
    ∃ (K : Subgroup G) (hNK : N ≤ K) (σ : Representation ℂ K ρ.obj) (hσ : IsSmooth σ)
      (hgen : ∀ (a : A) (v : ρ.obj), σ (ι.codRestrict K (fun a => hNK (hι a)) a) v =
        (ε.val a : ℂ) • v),
      (σ.comp (Subgroup.inclusion hNK) : Representation ℂ N ρ.obj) = ρ.obj.representation ∧
        σ.IsIrreducible ∧
        letI : K.FiniteIndex := Subgroup.finiteIndex_of_le hNK
        (genuineCoinduction K (Subgroup.isOpen_mono hNK hN) ι (fun a => hNK (hι a)) hcen ε
          ⟨SmoothRep.of σ hσ, hgen⟩).obj.representation.IsIrreducible := by
  obtain ⟨K, hNK, σ, hres, hirr, hdisj⟩ :=
    exists_maximal_extension N hcomm ρ.obj.representation hρ hS
  have hσ : IsSmooth σ := by
    apply isSmooth_of_isSmooth_comp_inclusion hNK hN
    rw [hres]
    exact ρ.obj.isSmooth
  have hgen : ∀ (a : A) (v : ρ.obj), σ (ι.codRestrict K (fun a => hNK (hι a)) a) v =
      (ε.val a : ℂ) • v := by
    intro a v
    have h := DFunLike.congr_fun hres (ι.codRestrict N hι a)
    change σ (Subgroup.inclusion hNK (ι.codRestrict N hι a)) = _ at h
    rw [show ι.codRestrict K (fun a => hNK (hι a)) a =
      Subgroup.inclusion hNK (ι.codRestrict N hι a) from rfl, h]
    exact ρ.property a v
  refine ⟨K, hNK, σ, hσ, hgen, hres, hirr, ?_⟩
  let : K.FiniteIndex := Subgroup.finiteIndex_of_le hNK
  let : K.Normal := CommutatorTwistModel.normal_of_commutator_mem K fun g h => by
    rw [← commutatorElement_def]
    exact hNK (hcomm g h)
  exact isIrreducible_genuineCoinduction K _ ι _ hcen ε _ hirr
    (conjugatesDisjoint_of_mackeyDisjoint hdisj)

end Generic

section CoveredLevi

open NormalizedTwoCocycle.Extension (projection)

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : GeneralLinear.BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (ω : Subgroup.center σ.Extension →* ℂˣ)

/-- **Existence of Mezo's metaplectic tensor product.** Let `τ` be an irreducible genuine smooth
representation of the determinant-power subgroup of the covered Levi, on a nonzero space, whose
self-intertwiners are scalar and on which the centre of the cover meets the subgroup through the
character `ω`. Its extension by `ω` to the product with the centre extends further, on the same
space, to an irreducible genuine smooth representation of some subgroup `K`, whose coinduction to
the covered Levi is irreducible. -/
theorem exists_irreducible_coveredLeviCoinduction :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (τ : GenuineSmoothRep.{uA, max uF uA, uV} (coveredLeviPowerCoefficientInclusion B e σ) ε)
      [Nontrivial τ.obj]
      (hω : CentralCharacterCompatible (coveredLeviAmbientCenter B σ) (coveredLeviPowerSubgroup B e σ)
        (coveredLeviCenterCharacter B σ ω) τ.obj.representation),
      τ.obj.representation.IsIrreducible →
      HasScalarSelfIntertwiners τ.obj.representation →
      let ext := coveredLeviCentralExtension B e σ (coveredLeviPowerOpenSubgroup B e σ he D).isOpen
        ε ω τ hω
      ∃ (K : Subgroup (leviPreimage B σ)) (hNK : coveredLeviCenterPowerSubgroup B e σ ≤ K)
        (ρ : Representation ℂ K ext.obj) (hρ : IsSmooth ρ)
        (hgen : ∀ (a : A) (v : ext.obj), ρ ((leviPreimageCoefficientInclusion B σ).codRestrict K
          (leviPreimageCoefficientInclusion_mem_of_le B e σ K (le_sup_right.trans hNK)) a) v =
            (ε.val a : ℂ) • v),
        (ρ.comp (Subgroup.inclusion hNK) : Representation ℂ _ ext.obj) = ext.obj.representation ∧
        ρ.IsIrreducible ∧
        (coveredLeviCoinduction B e σ he D ε K (le_sup_right.trans hNK)
          ⟨SmoothRep.of ρ hρ, hgen⟩).obj.representation.IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro τ _ hω hτ hS ext
  let : (coveredLeviCenterPowerSubgroup B e σ).FiniteIndex :=
    coveredLeviCenterPowerSubgroup_finiteIndex B e σ he
  have : Nontrivial ext.obj := ‹Nontrivial τ.obj›
  have hext : ext.obj.representation.IsIrreducible :=
    (isIrreducible_coveredLeviCentralExtension_iff B e σ _ ε ω τ hω).mpr hτ
  have hpow : ∀ h : coveredLeviPowerSubgroup B e σ,
      ext.obj.representation (Subgroup.inclusion le_sup_right h) = τ.obj.representation h :=
    coveredLeviCentralExtension_power B e σ _ ε ω τ hω
  have hSext : HasScalarSelfIntertwiners ext.obj.representation := by
    intro f
    obtain ⟨c, hc⟩ := hS (f.toLinearMap.intertwiningMap_of_isIntertwiningMap τ.obj.representation
      τ.obj.representation fun h v => by
        have := f.isIntertwining _ _ (Subgroup.inclusion le_sup_right h) v
        rw [hpow] at this
        exact this)
    refine ⟨c, IntertwiningMap.ext (LinearMap.ext fun v => ?_)⟩
    exact congrArg (fun g : τ.obj.representation.IntertwiningMap τ.obj.representation => g v) hc
  exact exists_irreducible_genuineCoinduction (coveredLeviCenterPowerSubgroup B e σ)
    (isOpen_coveredLeviCenterPowerSubgroup B e σ he D)
    (fun x y => (le_sup_right : coveredLeviPowerSubgroup B e σ ≤
      coveredLeviCenterPowerSubgroup B e σ) (commutatorElement_mem_coveredLeviPowerSubgroup B e σ x y))
    (leviPreimageCoefficientInclusion B σ)
    (leviPreimageCoefficientInclusion_mem_coveredLeviCenterPowerSubgroup B e σ)
    (leviPreimageCoefficientInclusion_mem_center B σ) ε ext hext hSext

end CoveredLevi

end Langlands.KazhdanPatterson
