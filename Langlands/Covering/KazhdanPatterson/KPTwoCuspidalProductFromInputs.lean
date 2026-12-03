import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductInputStatements
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductStatement
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence

/-! # Reduction of the two-cuspidal product criterion to its inputs -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

universe u

private theorem blockRealPowerCharacter_neg
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : Type u} [CommGroup A] {r : ℕ} (B : BlockShape r)
    (σ : CentralTwoCocycle (GeneralLinear r F) A) (a : Fin B.length → ℝ) :
    coveredLeviBlockRealPowerCharacter B σ (fun i => -a i) =
      (coveredLeviBlockRealPowerCharacter B σ a)⁻¹ := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, coe_coveredLeviBlockRealPowerCharacter,
    Real.rpow_neg (AbsoluteValue.nonneg _ _), Finset.prod_inv_distrib, Complex.ofReal_inv]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The maximal-Levi condition and Weyl transport give the unequal-rank and weak-equivalence
claims. On the cuspidal line, reflection of the real exponent and independence of the
realization extend the positive reducibility point to the full criterion. -/
theorem kpTwoCuspidalProduct_of_inputs
    (hU : KPMetaplecticTensorProductStatement.{u})
    (hRank : KPTwoBlockCuspidalReducibilityStatement.{u})
    (hWeyl : KPTwoBlockWeylConjugateStatement.{u})
    (hFactors : KPMetaplecticTensorProductFactorsStatement.{u})
    (hSwap : KPTwoBlockSwapIrreducibilityStatement.{u})
    (hSquare : KPCuspidalSquareIrreducibilityStatement.{u})
    (hExist : KPCuspidalReducibilityPointExistenceStatement.{u})
    (hUnique : KPCuspidalReducibilityPointUniquenessStatement.{u}) :
    KPTwoCuspidalProductStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε
  have rank := hRank F n hζ hn hA H hH c hc ψ hψ D ε
  have weyl := hWeyl F n hζ hn hA H hH c hc ψ hψ D ε
  have factors {r : ℕ} := hFactors F n hζ hn hA H hH c hc ψ hψ D ε (r := r)
  have swap := hSwap F n hζ hn hA H hH c hc ψ hψ D ε
  have square := hSquare F n hζ hn hA H hH c hc ψ hψ D ε
  have existPoint := hExist F n hζ hn hA H hH c hc ψ hψ D ε
  have uniquePoint := hUnique F n hζ hn hA H hH c hc ψ hψ D ε
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ h₁ h₂ hne ρ₁ ρ₂ hirr₁ hirr₂ hq₁ hq₂ B m ω τ hτ
    by_contra hbad
    exact hne (rank r₁ r₂ h₁ h₂ ρ₁ ρ₂ hirr₁ hirr₂ hq₁ hq₂ m ω τ hτ hbad).1
  · intro r h ρ₁ ρ₂ hirr₁ hirr₂ hq₁ hq₂ B m ω τ hτ
    let : TopologicalSpace (G (r + r)).Extension := (D (r + r)).topology
    by_cases hI : ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj τ).obj.IsIrreducible
    · exact Or.inl hI
    obtain ⟨_, g, hg, hg', a, T, hT⟩ := rank r r h h ρ₁ ρ₂ hirr₁ hirr₂ hq₁ hq₂ m ω τ hτ hI
    obtain ⟨τ', S, hτ', hS⟩ := weyl r h ρ₁ ρ₂ hirr₁ hirr₂ m ω τ hτ g hg hg'
    let π := twoBlocksFamily (T := fun s => letI := (D s).topology;
      GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ₁ ρ₂
    let π' := twoBlocksFamily (T := fun s => letI := (D s).topology;
      GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ₂ ρ₁
    let η : Fin B.length → ℝ := fun i => -a i
    let χ := coveredLeviBlockRealPowerCharacter B (G (r + r)) a
    let χ' := coveredLeviBlockRealPowerCharacter B (G (r + r)) η
    let τχ := (coveredLeviBlockRealPowerTwist B (G (r + r)) (D (r + r)) ε η).obj τ
    let πχ := kpBlockRealPowerTwist B ε (fun i => K (B.size i)) H c (fun i => D (B.size i)) π η
    let ωχ := χ'.comp (Subgroup.inclusion (center_le_leviPreimage B (G (r + r)))) * ω
    have hτχ := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B (G (r + r)) (D (r + r)) ε
      n hn (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two π η ω τ hτ
    have e : τχ ≅ τ' := by
      apply ObjectProperty.isoMk _
      apply SmoothRep.mkIso
      refine Representation.Equiv.mk (T.trans S) (fun x => ?_)
      apply LinearMap.ext
      intro v
      change S (T ((χ' x : ℂ) • τ.obj.representation x v)) = τ'.obj.representation x (S (T v))
      have hTx : T (τ.obj.representation x v) =
          (χ x : ℂ) • τ.obj.representation ⟨g * x.val * g⁻¹, hg x.val x.property⟩ (T v) := by
        rw [coe_coveredLeviBlockRealPowerCharacter]
        exact hT x v
      have hχx : (χ' x : ℂ) * (χ x : ℂ) = 1 := by
        rw [← Units.val_mul, show χ' = χ⁻¹ from blockRealPowerCharacter_neg B (G (r + r)) a,
          MonoidHom.inv_apply, inv_mul_cancel, Units.val_one]
      rw [T.map_smul, hTx, S.map_smul, S.map_smul, smul_smul, hχx, one_smul, hS]
    have hτ'χ := IsGenuineMetaplecticTensorProduct.of_iso B n (G (r + r)) hn (D (r + r)) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two e hτχ
    have hπ' (i : Fin B.length) : letI := (D (B.size i)).topology; (π' i).obj.IsIrreducible := by
      fin_cases i
      · exact hirr₂
      · exact hirr₁
    have hπχ (i : Fin B.length) : letI := (D (B.size i)).topology; (πχ i).obj.IsIrreducible := by
      let : TopologicalSpace (G (B.size i)).Extension := (D (B.size i)).topology
      apply (kpRealPowerTwist_isIrreducible_iff (inl (G (B.size i))) (projection (G (B.size i)))
        (D (B.size i)).continuous_projection (projection_inl (G (B.size i))) ε (η i) (π i)).mpr
      fin_cases i
      · exact hirr₁
      · exact hirr₂
    exact Or.inr ⟨η 0, factors B Nat.zero_lt_two m m πχ π' hπχ hπ' ωχ ω τ' hτ'χ hτ' 0⟩
  · intro r h ρ hirr hq
    let B := Shahidi.twoBlocks r r h h
    let : TopologicalSpace (G r).Extension := (D r).topology
    let : TopologicalSpace (G (r + r)).Extension := (D (r + r)).topology
    let Twist := kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
      (projection_inl (G r)) ε
    let factor := fun s : ℝ => (Twist s).obj ρ
    let Family := fun π₁ π₂ => twoBlocksFamily (T := fun s => letI := (D s).topology;
      GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h π₁ π₂
    let Comparison := NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (G (r + r)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)
    let CenterCharacter := Subgroup.center (G (r + r)).Extension →* ℂˣ
    let LeviRep := KPGenuineLeviSmoothRep.{u, u} (G (r + r)) (D (r + r)).topology ε B
    let Realizes (m : Comparison) := IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r))
      ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
    let Irreducible (τ : LeviRep) :=
      ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj τ).obj.IsIrreducible
    have factorIrr (s : ℝ) : (factor s).obj.IsIrreducible :=
      (kpRealPowerTwist_isIrreducible_iff (inl (G r)) (projection (G r)) (D r).continuous_projection
        (projection_inl (G r)) ε s ρ).mpr hirr
    have factorCuspidal (s : ℝ) : IsKPQuasicuspidal (G r) (D r) hn (factor s).obj.representation :=
      (isKPQuasicuspidal_realPowerTwist_iff (G r) (D r) hn s ρ.obj.representation).mpr hq
    have reflected (s : ℝ) (m : Comparison) (ω : CenterCharacter) (τ : LeviRep)
        (hτ : Realizes m (Family ρ (factor s)) ω τ) (ht : ¬ Irreducible τ) :
        ∃ (ω' : CenterCharacter) (τ' : LeviRep),
          Realizes m (Family ρ (factor (-s))) ω' τ' ∧ ¬ Irreducible τ' := by
      obtain ⟨_, g, hg, hg', _⟩ :=
        rank r r h h ρ (factor s) hirr (factorIrr s) hq (factorCuspidal s) m ω τ hτ ht
      obtain ⟨X, _, hX, _⟩ :=
        weyl r h ρ (factor s) hirr (factorIrr s) m ω τ hτ g hg hg'
      have hXI : ¬ Irreducible X := fun hI =>
        ht ((swap r h ρ (factor s) hirr (factorIrr s) hq (factorCuspidal s) m m ω τ X hτ hX).mpr hI)
      let τ' := (coveredLeviBlockRealPowerTwist B (G (r + r)) (D (r + r)) ε (fun _ => -s)).obj X
      let ω' := (coveredLeviBlockRealPowerCharacter B (G (r + r)) (fun _ => -s)).comp
        (Subgroup.inclusion (center_le_leviPreimage B (G (r + r)))) * ω
      have hτ' := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B (G (r + r)) (D (r + r)) ε
        n hn (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
        (Family (factor s) ρ) (fun _ => -s) ω X hX
      refine ⟨ω', τ', ?_, fun hI => hXI
        ((kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff
          (G (r + r)) (D (r + r)) hn B ε (-s) X).mp hI)⟩
      apply IsGenuineMetaplecticTensorProduct.of_block_isos B n (G (r + r)) hn (D (r + r)) ε
        (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two _ hτ'
      intro i
      refine Fin.cases (n := 1) ?_ (fun j => ?_) i
      · exact kpRealPowerTwistNegCancelIso (inl (G r)) (projection (G r)) (D r).continuous_projection
          (projection_inl (G r)) ε s ρ
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact Iso.refl _
    have independent (s : ℝ) (m m' : Comparison) (ω ω' : CenterCharacter) (τ τ' : LeviRep)
        (hτ : Realizes m (Family ρ (factor s)) ω τ) (hτ' : Realizes m' (Family ρ (factor s)) ω' τ') :
        Irreducible τ ↔ Irreducible τ' := by
      apply kpProduct_irreducibility_independent hU hζ hn hA H hH c hc ψ hψ D ε B Nat.zero_lt_two
        (by omega) m m' (Family ρ (factor s)) _ ω ω' τ τ' hτ hτ'
      intro i
      fin_cases i
      · exact hirr
      · exact factorIrr s
    obtain ⟨s₀, hs₀, m₀, ω₀, τ₀, hτ₀, hn₀⟩ := existPoint r h ρ hirr hq
    refine ⟨s₀, hs₀, ?_⟩
    intro B' m s ω τ hτ
    change (¬ Irreducible τ) ↔ s = s₀ ∨ s = -s₀
    constructor
    · intro ht
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · obtain ⟨ω', τ', hτ', ht'⟩ := reflected s m ω τ hτ ht
        have he := uniquePoint r h ρ hirr hq (-s) s₀ (neg_pos.mpr hs) hs₀ m m₀ ω' ω₀ τ' τ₀
          hτ' hτ₀ ht' hn₀
        exact Or.inr (neg_eq_iff_eq_neg.mp he)
      · have hτ' : Realizes m (Family ρ ρ) ω τ := by
          apply IsGenuineMetaplecticTensorProduct.of_block_isos B n (G (r + r)) hn (D (r + r)) ε
            (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two _ hτ
          intro i
          refine Fin.cases (n := 1) ?_ (fun j => ?_) i
          · exact Iso.refl _
          · have hj : j = 0 := Subsingleton.elim _ _
            subst j
            exact kpRealPowerTwistZeroIso (inl (G r)) (projection (G r)) (D r).continuous_projection
              (projection_inl (G r)) ε ρ
        exact False.elim (ht (square r h ρ hirr hq m ω τ hτ'))
      · exact Or.inl (uniquePoint r h ρ hirr hq s s₀ hs hs₀ m m₀ ω ω₀ τ τ₀ hτ hτ₀ ht hn₀)
    · rintro (he | he) hI
      · subst s
        exact hn₀ ((independent s₀ m m₀ ω ω₀ τ τ₀ hτ hτ₀).mp hI)
      · subst s
        obtain ⟨ω', τ', hτ', ht'⟩ := reflected s₀ m₀ ω₀ τ₀ hτ₀ hn₀
        exact ht' ((independent (-s₀) m m₀ ω ω' τ τ' hτ hτ').mp hI)

end Langlands.KazhdanPatterson
