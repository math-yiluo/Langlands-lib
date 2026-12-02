import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductStatement
import Langlands.Covering.KazhdanPatterson.MetaplecticProductIrreducibilityInvariance
import Langlands.KTheory.HilbertNormResidueLocalLawsProof

/-! # Irreducibility for different realizations of one Kazhdan–Patterson product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open GaloisCohomology (UnitsModPow unitsPow mem_unitsPow)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

universe u

private theorem steinbergKPCocycle_eq_twist_zero
    {F : Type u} [Field F] {A : Type u} [CommGroup A] {r n : ℕ}
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* A) (hn : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ) :
    steinbergKPCocycle hc ψ n hn hA H c =
      (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c) := by
  have cocycle_ext (σ τ : CentralTwoCocycle (GeneralLinear r F) A)
      (h : σ.toFun = τ.toFun) : σ = τ := by
    cases σ
    cases τ
    cases h
    rfl
  apply cocycle_ext
  funext p
  obtain ⟨g, h⟩ := p
  simp only [steinbergKPCocycle, CentralTwoCocycle.pointwiseMul_apply,
    powerBruhatKPCocycle_apply, determinantTwist_apply, zpow_zero, mul_one]

section HilbertSymbol

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hH in
private theorem hilbertSymbol_choice_skew (a b : Fˣ) : H b a = (H a b)⁻¹ := by
  have h : KTheory.hilbertNormResiduePairing hζ b a =
      (KTheory.hilbertNormResiduePairing hζ a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  rcases hH with rfl | rfl
  · exact h
  · exact congrArg Inv.inv h

include hH in
private theorem hilbertSymbol_choice_radical (a : Fˣ) :
    (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a := by
  let symbol := KTheory.hilbertNormResiduePairing hζ
  let q := KTheory.pairingOnUnitPowerQuotient n symbol
  have hp : Function.Injective q := (KTheory.hilbertNormResidue_localLaws hζ).2.1
  have radical : (∀ b, symbol a b = 1) ↔ ∃ z, z ^ n = a := by
    constructor
    · intro ha
      have h : q (a : UnitsModPow F n) = q 1 := by
        apply MonoidHom.ext
        intro b
        induction b using QuotientGroup.induction_on with
        | H b =>
          simp only [map_one, MonoidHom.one_apply]
          exact ha b
      exact mem_unitsPow.mp ((QuotientGroup.eq_one_iff _).mp (hp h))
    · rintro ⟨z, rfl⟩ b
      rw [map_pow, MonoidHom.pow_apply]
      exact Subtype.ext (symbol z b).property
  rcases hH with rfl | rfl
  · exact radical
  · simpa only [symbol, MonoidHom.inv_apply, inv_eq_one] using radical

end HilbertSymbol

set_option maxHeartbeats 1500000 in
/-- Given metaplectic tensor product uniqueness, all realizations with fixed block factors
have the same irreducibility predicate for normalized induction. -/
theorem kpProduct_irreducibility_independent
    (hU : KPMetaplecticTensorProductStatement.{u})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ)
    (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      {r : ℕ} (B : BlockShape r) (hB : 0 < B.length) (_hr : 0 < r)
      (m m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (π : ∀ i : Fin B.length,
        letI : TopologicalSpace (G (B.size i)).Extension := (D (B.size i)).topology
        GenuineSmoothRep.{u, u, u} (inl (G (B.size i))) ε),
      (∀ i, letI : TopologicalSpace (G (B.size i)).Extension := (D (B.size i)).topology
        (π i).obj.IsIrreducible) →
      ∀ (ω ω' : Subgroup.center (G r).Extension →* ℂˣ)
        (τ τ' : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B),
        IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
          (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ →
        IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
          (fun i => K (B.size i)) H c m' hA (fun i => D (B.size i)) hB π ω' τ' →
        letI : TopologicalSpace (G r).Extension := (D r).topology
        ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ).obj.IsIrreducible ↔
          ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ').obj.IsIrreducible := by
  intro K G D ε r B hB hr m m' π hirr ω ω' τ τ' hτ hτ'
  let : TopologicalSpace (G r).Extension := (D r).topology
  have hskew := hilbertSymbol_choice_skew hζ H hH
  have hrad := hilbertSymbol_choice_radical hζ H hH
  have hskew' (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    simp only [MonoidHom.inv_apply]
    rw [hskew a b, inv_inv, inv_mul_cancel]
  have hg (s : ℕ) : steinbergKPCocycle (hc s) (ψ s) n hn hA H c = G s :=
    steinbergKPCocycle_eq_twist_zero (hc s) (ψ s) hn hA H c
  have hdiag (s : ℕ) (t v : Fin s → Fˣ) :
      (G s) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v := by
    rw [← hg s]
    exact steinbergKPCocycle_diagonal (hc s) (ψ s) n hn hA H c
      (fun i x y => hψ s (TypeARoot.simple i) x y) hskew' t v
  have hU' := hU F n hζ hn hA H hH c B hB (hc r) (ψ r)
    (fun i => hc (B.size i)) (fun i => ψ (B.size i)) (hψ r) (fun i => hψ (B.size i))
  let Unique (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) : Prop :=
    ∀ (mσ : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        σ (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (Dσ : LocalSplitData (projection σ)) (ωσ : Subgroup.center σ.Extension →* ℂˣ),
      letI : TopologicalSpace σ.Extension := Dσ.topology
      ∀ X Y : KPGenuineLeviSmoothRep.{u, u} σ Dσ.topology ε B,
        IsGenuineMetaplecticTensorProduct B n σ hn Dσ ε (fun i => K (B.size i)) H c mσ hA
          (fun i => D (B.size i)) hB π ωσ X →
        IsGenuineMetaplecticTensorProduct B n σ hn Dσ ε (fun i => K (B.size i)) H c mσ hA
          (fun i => D (B.size i)) hB π ωσ Y →
        Nonempty (X ≅ Y)
  have huniq : Unique (steinbergKPCocycle (hc r) (ψ r) n hn hA H c) := by
    intro mσ Dσ ωσ
    exact (hU' mσ Dσ (fun i => D (B.size i)) ε π hirr ωσ).2
  exact kpNormalizedInduction_isIrreducible_iff_of_tensor_products B (G r) hn (D r) ε
    (fun i => K (B.size i)) H c m m' hA (fun i => D (B.size i)) hB π hirr hr hskew hrad
    (hdiag r) (fun i => hdiag (B.size i)) ω ω' τ τ' hτ hτ'
    ((congrArg Unique (hg r)).mp huniq m (D r) ω')


end Langlands.KazhdanPatterson
