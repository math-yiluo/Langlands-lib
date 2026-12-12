import Langlands.Covering.KazhdanPatterson.KPRankTwoCentralCharacters
import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationStatement
import Langlands.BaseChange.OrdinaryWeylDifferential

/-! # The rank-two relation and injectivity from star character determination -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- The relation in `KPRankTwoLocalCorrespondenceStatement`, combining the character
identity with the scalar compatibility condition. -/
def KPRankTwoCorresponds {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H 0))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (L : KPGenuineSmoothRep.{0, 0} (K.pointwiseMul (determinantTwist H 0)) D.topology ε)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear 2 F) W) : Prop :=
  let G := K.pointwiseMul (determinantTwist H 0)
  letI := D.topology
  letI := D.isTopologicalGroup
  IsKPCharacterLift hn K H 0 D ε L.obj.representation π ∧
    ∃ (ω : Fˣ →* ℂˣ) (ωt : Subgroup.center G.Extension →* ℂˣ),
      HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt ∧
      HasScalarCharacter π GeneralLinear.scalar ω ∧
      ∀ z : Fˣ, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z

/-- The central character of a genuine irreducible representation is genuine. -/
theorem rankTwo_genuine_centralCharacter {F : Type} [Field F] {n : ℕ}
    (G : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G.Extension V)
    (hirr : ρ.IsIrreducible) (hg : ∀ a v, ρ (inl G a) v = (ε.val a : ℂ) • v)
    (ωt : Subgroup.center G.Extension →* ℂˣ)
    (hω : HasScalarCharacter ρ (Subgroup.center G.Extension).subtype ωt) :
    ∀ a, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a := by
  let : ρ.IsIrreducible := hirr
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G.Extension) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  intro a
  apply Units.ext
  exact smul_left_injective ℂ hv ((hω ⟨inl G a, G.inl_mem_center a⟩ v).symm.trans (hg a v))

/-- Star character determination implies injectivity even when the ordinary
representations are given on different spaces. -/
theorem rankTwo_injective_of_star (hstar : KPStarCharacterDeterminationStatement) :
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
      (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H 0)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    letI := D.isTopologicalGroup
    let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
    ∀ (L L' : Rep) (W W' : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
        [Module ℂ W'] (π : Representation ℂ (GeneralLinear 2 F) W)
        (π' : Representation ℂ (GeneralLinear 2 F) W'),
      KPRankTwoCorresponds hn hA K H D ε L π →
      KPRankTwoCorresponds hn hA K H D ε L' π' → Nonempty (π.Equiv π') → Nonempty (L ≅ L') := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH hc ψ hψ K G D ε Rep L L' W W' _ _ _ _ π π'
  rintro ⟨hl, ω, χ, hχ, hω, hr⟩ ⟨hl', ω', χ', hχ', hω', hr'⟩ ⟨e⟩
  have he (g) (v) : e.toLinearEquiv (π g v) = π' g (e.toLinearEquiv v) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v
  have hw : ω = ω' := by
    let : π.IsIrreducible := hl.2.2.1
    let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear 2 F)) π.asModule
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    ext z
    have h := he (GeneralLinear.scalar z) v
    rw [hω, map_smul, hω'] at h
    exact smul_left_injective ℂ (e.toLinearEquiv.map_ne_zero_iff.mpr hv) h
  subst ω'
  have hd := rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ
  have hroot (a : rootsOfUnity n F) : ω a = 1 := by
    obtain ⟨w, hw, hcomp⟩ := rankTwo_centralCharacter_restrict hA H G χ hd
    exact (hr a).symm.trans ((hcomp a).trans (hw a))
  have huniq := rankTwo_centralCharacter_existsUnique hn hA H G hd
    (hilbertNormResiduePairing_skew hζ hH) (hilbertNormResiduePairing_radical hζ hH) ε ω hroot
  have heq : χ = χ' := huniq.unique
    ⟨rankTwo_genuine_centralCharacter G ε _ hl.1 hl.2.1 χ hχ, hr⟩
    ⟨rankTwo_genuine_centralCharacter G ε _ hl'.1 hl'.2.1 χ' hχ', hr'⟩
  subst χ'
  obtain ⟨hi, _, _, hL, hπ, hrel⟩ := hl
  obtain ⟨hi', _, _, hL', hπ', hrel'⟩ := hl'
  refine hstar F n hζ hn hA H hH 2 (by decide) 0 hc ψ hψ D ε χ L L' hi hi' hχ hχ' hL hL' ?_
  intro x hx
  obtain ⟨a, b, ha, hb, haeq⟩ := hrel x hx
  obtain ⟨a', b', ha', hb', haeq'⟩ := hrel' x hx
  refine ⟨a, ha, ?_⟩
  have hΔ : (kpWeylDiscriminantFactor (x ^ n) : ℂ) ≠ 0 := by
    obtain ⟨hu, heD⟩ := BaseChange.det_ordinaryWeylDifferential (x ^ n) hx
    have hD : BaseChange.weylDiscriminant (x ^ n) ≠ 0 := heD ▸ hu.ne_zero
    exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hD)).ne'
  have ha'' : a = a' := by
    have := LocalFieldTopology.t2Space F
    have := LocalFieldTopology.generalLinear_t2Space F 2
    have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    apply mul_left_cancel₀ hΔ
    rw [haeq, haeq']
    congr 1
    refine finsum_congr fun t => finsum_congr fun ht => ?_
    have hbπ := (JacquetLanglands.hasCharacterValue_iff_of_equivariant π hπ π' hπ'
      e.toLinearEquiv he t (b t)).mp (hb t ht)
    rw [hbπ.unique (hb' t ht)]
  exact ha'' ▸ ha'

end Langlands.KazhdanPatterson
