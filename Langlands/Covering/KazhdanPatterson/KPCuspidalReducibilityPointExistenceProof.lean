import Langlands.Covering.KazhdanPatterson.KPCuspidalSquareIrreducibilityProof
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.Covering.KazhdanPatterson.BLSBlockFormulaProof
import Langlands.Covering.KazhdanPatterson.KPTwoBlockWeylConjugateProof
import Langlands.Covering.KazhdanPatterson.KPBalancedJacquetMap
import Langlands.Covering.KazhdanPatterson.KPBalancedContinuation
import Langlands.Covering.KazhdanPatterson.KPRealTwistTransport
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.KPAdjacentTwistReducibility

/-! # Existence of a positive reducibility point on a genuine cuspidal line -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape blockSum scalar)
open Geometric (blockIndex blockIndex_index)
open Shahidi Aubert.General
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

/-- The lifted signed block swap lies outside the covered equal-block Levi. Its projection has
the negative identity matrix in the upper-right block. -/
private theorem kpSignedBlockWeyl_not_mem_leviPreimage {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r n : ℕ}
    (hr : 0 < r) (σ : CentralTwoCocycle (GeneralLinear (r + r) F) (rootsOfUnity n F))
    (hn : (n : F) ≠ 0) :
    kpSignedBlockWeyl σ hn hr ∉ leviPreimage (twoBlocks r r hr hr) σ := by
  intro h
  change projection σ (kpSignedBlockWeyl σ hn hr) ∈ (twoBlocks r r hr hr).leviSubgroup F at h
  rw [projection_kpSignedBlockWeyl, signedBlockWeyl_eq_sign_mul_blockWeyl] at h
  have hs : blockSum (n := r) (m := r) (scalar (n := r) (-1 : Fˣ), 1) ∈
      (twoBlocks r r hr hr).leviSubgroup F :=
    ⟨(twoBlockLeviEquiv hr hr F).symm (scalar (-1 : Fˣ), 1), by
      rw [twoBlocks_leviEmbedding]; rfl⟩
  have hW := ((twoBlocks r r hr hr).leviSubgroup F).mul_mem
    (((twoBlocks r r hr hr).leviSubgroup F).inv_mem hs) h
  rw [inv_mul_cancel_left, mem_leviSubgroup_iff_blockIndex] at hW
  let a : Fin r := ⟨0, hr⟩
  have h₀ : blockIndex (twoBlocks r r hr hr) (a.castAdd r) = 0 := by
    rw [← twoBlocks_index_first hr hr a]
    exact blockIndex_index (twoBlocks r r hr hr) 0 a
  have h₁ : blockIndex (twoBlocks r r hr hr) (a.natAdd r) = 1 := by
    rw [← twoBlocks_index_second hr hr a]
    exact blockIndex_index (twoBlocks r r hr hr) 1 a
  have hne : blockIndex (twoBlocks r r hr hr) (a.castAdd r) ≠
      blockIndex (twoBlocks r r hr hr) (Fin.cast (Nat.add_comm r r) (a.natAdd r)) := by
    rw [Fin.cast_eq_self, h₀, h₁]
    exact Fin.zero_ne_one
  have h₁ := hW _ _ hne
  rw [blockWeyl_top_right, ite_eq_left rfl] at h₁
  exact one_ne_zero h₁

/-- A linear equivalence that intertwines the conjugated action with another action is an
isomorphism out of the conjugation transport. -/
private def conjugationIsoOfLinearEquiv {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : G) {M : Subgroup G} (hM : ∀ x : G, x ∈ M ↔ g⁻¹ * x * g ∈ M)
    (A A' : SmoothRep.{0, u, u} ℂ M) (T : A ≃ₗ[ℂ] A')
    (hT : ∀ (x : M) (v : A),
      T (A.representation (conjugationEquiv g hM x) v) = A'.representation x (T v)) :
    (conjugationFunctor g hM).obj A ≅ A' :=
  SmoothRep.mkIso (Representation.Equiv.mk T (fun x => LinearMap.ext (fun v => hT x v)))

set_option linter.style.haveILetI false in
/-- The Weyl transport of the equal-block Levi is isomorphic to any representation linked to
it by a linear equivalence intertwining the conjugated action. -/
private def kpEqualBlockWeylConjugateIsoOfLinearEquiv {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r n : ℕ}
    (hr : 0 < r) (σ : CentralTwoCocycle (GeneralLinear (r + r) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (A A' : SmoothRep.{0, u, u} ℂ (leviPreimage (twoBlocks r r hr hr) σ)) (T : A ≃ₗ[ℂ] A'),
      (∀ (x : leviPreimage (twoBlocks r r hr hr) σ) (v : A),
        T (A.representation (conjugationEquiv (kpSignedBlockWeyl σ hn hr)
          (Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr)) x) v) =
          A'.representation x (T v)) →
      ((kpEqualBlockWeylConjugate σ D hn hr).obj A ≅ A') :=
  letI := D.topology
  letI := D.isTopologicalGroup
  fun A A' T hT => conjugationIsoOfLinearEquiv (kpSignedBlockWeyl σ hn hr)
    (Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr)) A A' T hT

section Shift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (hr : 0 < r) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ k, CentralTwoCocycle (GeneralLinear k F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ k, LocalSplitData (projection ((K k).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (ρ : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε)

local notation "G" => fun k => CentralTwoCocycle.pointwiseMul (K k) (determinantTwist H c)
local notation "B" => Shahidi.twoBlocks r r hr hr
local notation "κ" => fun i : Fin (BlockShape.length B) => K (BlockShape.size B i)
local notation "Dᵢ" => fun i : Fin (BlockShape.length B) => D (BlockShape.size B i)
local notation "member" => kpTwoBlockTwistMember K H c D ε ρ

/-- Two further real twists of the member at `t` give the member at `a + (b + t)`. -/
private def memberShiftIso (a b t d : ℝ) (h : a + (b + t) = d) :
    letI := (D r).topology
    (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
      (projection_inl (G r)) ε a).obj
      ((kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
        (projection_inl (G r)) ε b).obj (member t)) ≅ member d :=
  letI := (D r).topology
  let ν := kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
    (projection_inl (G r)) ε
  let add := kpRealPowerTwistAddIso (inl (G r)) (projection (G r)) (D r).continuous_projection
    (projection_inl (G r)) ε
  (ν a).mapIso (add b t ρ) ≪≫ add a (b + t) ρ ≪≫ eqToIso (congrArg (fun x => (ν x).obj ρ) h)

/-- Two further real twists of the member at `t` with total exponent `a + (b + t) = 0`
return the base representation. -/
private def memberShiftZeroIso (a b t : ℝ) (h : a + (b + t) = 0) :
    letI := (D r).topology
    (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
      (projection_inl (G r)) ε a).obj
      ((kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
        (projection_inl (G r)) ε b).obj (member t)) ≅ ρ :=
  letI := (D r).topology
  memberShiftIso K H c D ε ρ a b t 0 h ≪≫ kpRealPowerTwistZeroIso (inl (G r)) (projection (G r))
    (D r).continuous_projection (projection_inl (G r)) ε ρ

/-- If the balanced twist at `s` of a metaplectic tensor product of two copies of the member at
`t` has reducible normalized induction, then so does a metaplectic tensor product of the pair
`(ρ, ρ ν ^ s)`: twist every block by `s / 2 - t`. -/
private theorem exists_shifted_pair_of_balanced (t s : ℝ)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) (G (r + r))
      (MonoidHom.id (rootsOfUnity n F)) ((B).leviEmbedding F))
    (Ω : Subgroup.center (G (r + r)).Extension →* ℂˣ)
    (A : KPGenuineLeviSmoothRep.{u, u} (G (r + r)) (D (r + r)).topology ε B)
    (h : IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε κ H c m hA
      Dᵢ Nat.zero_lt_two
      (kpBlockRealPowerTwist B ε κ H c Dᵢ
        (twoBlocksFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
          hr hr (member t) (member t)) (kpBalancedExponents hr s)) Ω A)
    (hred : letI := (D (r + r)).topology
      ¬ ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj A).obj.IsIrreducible) :
    ∃ (ω : Subgroup.center (G (r + r)).Extension →* ℂˣ)
      (τ : KPGenuineLeviSmoothRep.{u, u} (G (r + r)) (D (r + r)).topology ε B),
      IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε κ H c m hA
        Dᵢ Nat.zero_lt_two
        (twoBlocksFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
          hr hr ρ (member s)) ω τ ∧
      ¬ (letI := (D (r + r)).topology
        ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj τ).obj.IsIrreducible) := by
  let : TopologicalSpace (G (r + r)).Extension := (D (r + r)).topology
  let σ := G (r + r)
  let a : Fin (B).length → ℝ := fun _ => s / 2 - t
  let factors := kpBlockRealPowerTwist B ε κ H c Dᵢ
    (twoBlocksFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
      hr hr (member t) (member t)) (kpBalancedExponents hr s)
  let target := twoBlocksFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
    hr hr ρ (member s)
  have hA' := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B σ (D (r + r)) ε
    n hn κ H c m hA Dᵢ Nat.zero_lt_two factors a Ω A h
  have e : (i : Fin 2) →
      (letI := (D ((B).size i)).topology
      kpBlockRealPowerTwist B ε κ H c Dᵢ factors a i ≅ target i) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i)
    · exact memberShiftZeroIso K H c D ε ρ (s / 2 - t) (-s / 2) t (by ring)
    · exact memberShiftIso K H c D ε ρ (s / 2 - t) (s / 2) t s (by ring)
  refine ⟨_, _, IsGenuineMetaplecticTensorProduct.of_block_isos B n σ hn (D (r + r)) ε κ H c m
    hA Dᵢ Nat.zero_lt_two e hA', fun hi => hred ?_⟩
  exact (kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff σ (D (r + r)) hn B ε
    (s / 2 - t) A).mp hi

end Shift

set_option maxHeartbeats 4000000 in
/-- Kaplan, Lapid and Zou, proof of Proposition 6.10(2): some positive member of the
balanced family of an irreducible quasicuspidal genuine representation is reducible. -/
theorem kpCuspidalReducibilityPointExistence :
    KPCuspidalReducibilityPointExistenceStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r hr ρ hρi hρQ
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ r =>
    intro B
    let σ := G (r.succ + r.succ)
    let D' := D (r.succ + r.succ)
    let η := G r.succ
    let D₀ := D r.succ
    let : TopologicalSpace η.Extension := D₀.topology
    let : TopologicalSpace σ.Extension := D'.topology
    let : IsTopologicalGroup σ.Extension := D'.isTopologicalGroup
    let : LocallyCompactSpace (GeneralLinear (r.succ + r.succ) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F _
    let : LocallyCompactSpace σ.Extension := D'.locallyCompactSpace
    let : NonarchimedeanGroup (GeneralLinear (r.succ + r.succ) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F _
    let : NonarchimedeanGroup σ.Extension := D'.nonarchimedeanGroup
    have hskew (x y : Fˣ) : H x y * H y x = 1 := by
      rcases hH with h | h
      · rw [h]; exact KTheory.hilbertNormResidue_mul_swap hζ x y
      · rw [h]
        simp only [MonoidHom.inv_apply]
        have hs : KTheory.hilbertNormResiduePairing hζ x y *
            KTheory.hilbertNormResiduePairing hζ y x = 1 :=
          KTheory.hilbertNormResidue_mul_swap hζ x y
        rw [← mul_inv, hs, inv_one]
    let Dᵢ := fun i : Fin B.length => D (B.size i)
    let m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) σ
        (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F) :=
      blsBlockMapData_of_finiteCoefficients (by omega) B (fun i => hc (B.size i)) (hc _)
        (fun i => ψ (B.size i)) (ψ _) n hn hA H c hskew (fun i => hψ (B.size i)) (hψ _)
    let ν (s : ℝ) := kpRealPowerTwist (inl η) (projection η) D₀.continuous_projection
      (projection_inl η) ε s
    obtain ⟨t, ⟨b⟩⟩ :=
      exists_isUnitarizable_kpRealPowerTwist_of_isKPQuasicuspidal η D₀ hn hr ε ρ hρi hρQ
    let π := (ν t).obj ρ
    have hπi : π.obj.IsIrreducible := (kpRealPowerTwist_isIrreducible_iff (inl η) (projection η)
      D₀.continuous_projection (projection_inl η) ε t ρ).mpr hρi
    have hπQ : IsKPQuasicuspidal η D₀ hn π.obj.representation :=
      (isKPQuasicuspidal_realPowerTwist_iff η D₀ hn t ρ.obj.representation).mpr hρQ
    have hπa := isAdmissible_of_isKPQuasicuspidal_via_compactCoefficients η D₀ hn hr π.obj hπi hπQ
    have hϖ := AllField.RankinSelberg.TwoBlockConvergence.uniformizerUnit_isUniformizingElement F
    obtain ⟨ω₀, τ₀, hτ₀, hτ₀a, ⟨b₀⟩, _⟩ :=
      exists_kpEqualBlockProduct_nonscalarJacquet σ D' hn hA K H c m D ε π hϖ hπa hπi b
    let Pairs (X Y : GenuineSmoothRep.{u, u, u} (inl η) ε) :=
      twoBlocksFamily (T := fun s => letI := (D s).topology;
        GenuineSmoothRep.{u, u, u} (inl (G s)) ε) hr hr X Y
    have hππ (i : Fin B.length) : letI := (Dᵢ i).topology; (Pairs π π i).obj.IsIrreducible := by
      fin_cases i <;> exact hπi
    -- Uniqueness of the realization, transported from the parameter-`c` cocycle.
    let U (σ' : CentralTwoCocycle (GeneralLinear (r.succ + r.succ) F) (rootsOfUnity n F)) :
        Prop :=
      ∀ (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) σ'
          (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
        (D'₀ : LocalSplitData (projection σ')) (ω : Subgroup.center σ'.Extension →* ℂˣ),
        letI := D'₀.topology
        ∀ X Y : KPGenuineLeviSmoothRep.{u, u} σ' D'₀.topology ε B,
          IsGenuineMetaplecticTensorProduct B n σ' hn D'₀ ε (fun i => K (B.size i)) H c m' hA
            Dᵢ Nat.zero_lt_two (Pairs π π) ω X →
          IsGenuineMetaplecticTensorProduct B n σ' hn D'₀ ε (fun i => K (B.size i)) H c m' hA
            Dᵢ Nat.zero_lt_two (Pairs π π) ω Y →
          Nonempty (X ≅ Y)
    have hU₀ : U (steinbergKPCocycle (hc _) (ψ _) n hn hA H c) := by
      intro m' D'₀ ω
      exact (kpMetaplecticTensorProduct F n hζ hn hA H hH c B Nat.zero_lt_two (hc _) (ψ _)
        (fun i => hc (B.size i)) (fun i => ψ (B.size i)) (hψ _) (fun i => hψ (B.size i))
        m' D'₀ Dᵢ ε (Pairs π π) hππ ω).2
    have hU : U σ := (congrArg U (steinbergKPCocycle_eq_twist_zero (hc _) (ψ _) hn hA H c)).mp hU₀
    -- The realization is isomorphic to its Weyl transport.
    have hW : Nonempty ((kpEqualBlockWeylConjugate σ D' hn hr).obj τ₀.obj ≅ τ₀.obj) := by
      let w := kpSignedBlockWeyl σ hn hr
      have hM := Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr)
      have hg (x : σ.Extension) (hx : x ∈ leviPreimage B σ) :
          w⁻¹ * x * w⁻¹⁻¹ ∈ leviPreimage B σ := by
        rw [inv_inv]
        exact (hM x).mp hx
      have hnot : w⁻¹ ∉ leviPreimage B σ := fun h =>
        kpSignedBlockWeyl_not_mem_leviPreimage hr σ hn (by
          simpa only [inv_inv] using (leviPreimage B σ).inv_mem h)
      obtain ⟨τ', T, hτ', hT⟩ := kpTwoBlockWeylConjugate F n hζ hn hA H hH c hc ψ hψ D ε
        r.succ hr π π hπi hπi m ω₀ τ₀ hτ₀ w⁻¹ hg hnot
      obtain ⟨e⟩ := hU m D' ω₀ τ' τ₀ hτ' hτ₀
      refine ⟨kpEqualBlockWeylConjugateIsoOfLinearEquiv hr σ D' hn τ₀.obj τ'.obj T
        (fun x v => ?_) ≪≫ (_root_.CategoryTheory.ObjectProperty.ι _).mapIso e⟩
      have hx : conjugationEquiv w hM x = ⟨w⁻¹ * x.1 * w⁻¹⁻¹, hg x.1 x.2⟩ :=
        Subtype.ext (by
          rw [conjugationEquiv_apply]
          exact (congrArg (fun y => w⁻¹ * x.1 * y) (inv_inv w)).symm)
      rw [hx]
      exact hT x v
    have hI₀ := kpCuspidalSquareIrreducibility
      F n hζ hn hA H hH c hc ψ hψ D ε r.succ hr π hπi hπQ m ω₀ τ₀ hτ₀
    let exponents (s : ℝ) := kpBalancedExponents hr s
    let As (s : ℝ) := (coveredLeviBlockRealPowerTwist B σ D' ε (exponents s)).obj τ₀
    let Ω (s : ℝ) := (coveredLeviBlockRealPowerCharacter B σ (exponents s)).comp
      (Subgroup.inclusion (center_le_leviPreimage B σ)) * ω₀
    let Factors (s : ℝ) := kpBlockRealPowerTwist B ε (fun i => K (B.size i)) H c Dᵢ
      (Pairs π π) (exponents s)
    have hAs (s : ℝ) :
        IsGenuineMetaplecticTensorProduct B n σ hn D' ε (fun i => K (B.size i)) H c m hA Dᵢ
          Nat.zero_lt_two (Factors s) (Ω s) (As s) :=
      IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B σ D' ε n hn
        (fun i => K (B.size i)) H c m hA Dᵢ Nat.zero_lt_two (Pairs π π) (exponents s) ω₀ τ₀ hτ₀
    have hQ (s : ℝ) : IsKPLeviQuasicuspidal σ D' hn B (As s).obj.representation :=
      kpMetaplecticTensor_quasicuspidal (hτ := hAs s) (hFactors := fun i => by
        fin_cases i <;>
          exact (isKPQuasicuspidal_realPowerTwist_iff η D₀ hn _ π.obj.representation).mpr hπQ)
    have hmaps (s : ℝ) (_hs : 0 < s) :
        ∃ (f : ((kpNormalizedInduction σ D' hn ε B).obj (As s)).obj.representation.IntertwiningMap
            ((kpNormalizedInduction σ D' hn ε B).obj (As (-s))).obj.representation)
          (v : ((kpNormalizedInduction σ D' hn ε B).obj (As s)).obj), f v ≠ 0 :=
      exists_kpBalancedInductionMap_of_cuspidal hr σ D' hn s ε τ₀ hτ₀.1 hW hQ
    obtain ⟨s, hs, hred⟩ := exists_pos_reducible_kpBalanced_of_opposite_map
      hr σ D' hn ε τ₀ hτ₀.1 hτ₀a b₀ hI₀ hmaps
    -- Shift both blocks by `s / 2 - t` to return to the pair `(ρ, ρ ν ^ s)`.
    obtain ⟨ω, τ, hτ, hτred⟩ := exists_shifted_pair_of_balanced hr hn hA K H c D ε
      ρ t s m (Ω s) (As s) (hAs s) hred
    exact ⟨s, hs, m, ω, τ, hτ, hτred⟩

end Langlands.KazhdanPatterson
