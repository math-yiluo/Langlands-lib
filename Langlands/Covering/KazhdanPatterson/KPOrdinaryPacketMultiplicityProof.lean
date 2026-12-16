import Langlands.Covering.KazhdanPatterson.KPOrdinaryPacketMultiplicityStatement
import Langlands.Covering.KazhdanPatterson.KPOrdinaryPacketSupportProof
import Langlands.Covering.KazhdanPatterson.KPOutsideScalarMultiplicityProof
import Langlands.Representation.Hecke.UnitaryCornerCharacter
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence
open scoped _root_.InnerProductSpace

section Corner
open Langlands.Hecke

/-- In an irreducible subspace on which translations commute, one nonzero
fixed vector makes the whole subspace fixed. -/
private theorem all_fixed {A G E : Type} [Group A] [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (σ : Representation ℂ A E) (j₀ : G →* A)
    (hσ : ∀ a x y, ⟪σ a x, σ a y⟫_ℂ = ⟪x, y⟫_ℂ) (S : Set G) (P : Submodule ℂ E)
    (hp : IsIrreducibleSubrepresentation σ P)
    (hc : ∀ a b, ∀ x ∈ P, σ a (σ b x) = σ b (σ a x))
    (h : ∃ x ∈ P, x ≠ 0 ∧ ∀ k ∈ S, σ (j₀ k) x = x) :
    ∀ x ∈ P, ∀ k ∈ S, σ (j₀ k) x = x := by
  let Q := fixedIn (σ.comp j₀) P S
  have hQ : IsClosed (Q : Set E) := isClosed_fixedIn (σ.comp j₀) (fun g => hσ (j₀ g)) hp.1 S
  have hi : ∀ a, ∀ x ∈ Q, σ a x ∈ Q := by
    intro a x hx
    refine ⟨hp.2.2.1 a x hx.1, fun k hk => ?_⟩
    exact (hc (j₀ k) a x hx.1).trans (congrArg (σ a) (hx.2 k hk))
  rcases hp.2.2.2 Q (fun _ hx => hx.1) hQ hi with he | he
  · obtain ⟨x, hx, hn, hf⟩ := h
    have hm : x ∈ Q := ⟨hx, hf⟩
    rw [he, Submodule.mem_bot] at hm
    contradiction
  intro x hx
  have hm : x ∈ Q := he.symm ▸ hx
  exact hm.2

private theorem scalar_of_corner {A G E : Type} [Group A] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (σ : Representation ℂ A E) (j₀ : G →* A)
    (hσ : ∀ a x y, ⟪σ a x, σ a y⟫_ℂ = ⟪x, y⟫_ℂ)
    (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (χ : HeckeAlgebra.Corner μ K hK → ℂ) (g : G) :
    ∃ c : ℂ, ∀ P : Submodule ℂ E, IsIrreducibleSubrepresentation σ P →
      (∀ a b, ∀ x ∈ P, σ a (σ b x) = σ b (σ a x)) →
      (∃ x : fixedVectors (smoothPart (σ.comp j₀)) K.toSubgroup, x.val.val ∈ P ∧ x ≠ 0) →
      (∀ (h : HeckeAlgebra.Corner μ K hK) (x : fixedVectors (smoothPart (σ.comp j₀)) K.toSubgroup),
        x.val.val ∈ P → cornerAction μ (smoothPart (σ.comp j₀)) (isSmooth_smoothPart _) K hK h x = χ h • x) →
      ∀ x ∈ P, σ (j₀ g) x = c • x := by
  let ρ := σ.comp j₀
  let T := HeckeAlgebra.Corner.doubleCoset K hK μ g
  let d : ℂ := ((μ.real (K : Set G))⁻¹ * μ.real (TestFunction.doubleCosetSet K g) : ℝ)
  have hd : d ≠ 0 := by
    have hK0 : 0 < μ.real (K : Set G) := by
      simpa using measureReal_doubleCosetSet_pos μ K hK 1
    exact Complex.ofReal_ne_zero.mpr
      (mul_pos (inv_pos.mpr hK0) (measureReal_doubleCosetSet_pos μ K hK g)).ne'
  let c := χ T / d
  refine ⟨c, ?_⟩
  rintro P hp hc ⟨w, hw, hn⟩ he x hx
  have hf := all_fixed σ j₀ hσ (K : Set G) P hp hc
    ⟨w.val.val, hw, fun hz => hn (Subtype.ext (Subtype.ext hz)), smoothFixed_fixed K ρ w⟩
  let y := σ (j₀ g) x - c • x
  have hy : y ∈ P := P.sub_mem (hp.2.2.1 _ _ hx) (P.smul_mem _ hx)
  let v := toSmoothFixed K ρ x (hf x hx)
  have h := inner_cornerAction_doubleCoset μ K hK ρ (fun a => hσ (j₀ a)) g v (hf y hy)
  rw [he _ v hx] at h
  change ⟪y, χ T • x⟫_ℂ = d * ⟪y, σ (j₀ g) x⟫_ℂ at h
  rw [inner_smul_right] at h
  have heq : ⟪y, y⟫_ℂ = 0 := by
    change ⟪y, σ (j₀ g) x - c • x⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, sub_eq_zero]
    apply mul_left_cancel₀ hd
    rw [← h, ← mul_assoc, show d * c = χ T by exact mul_div_cancel₀ _ hd]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp heq)

end Corner
open scoped CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

namespace RankTwoMoments
set_option backward.isDefEq.respectTransparency false
open OperatorDeterminantSlice Filter Langlands.BaseChange
variable {K : Type} [Field K] [NumberField K]

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
local notation "H" => CanonicalL2 K 1

attribute [local instance] discreteHeckeLocalTopology discreteHeckeLocalTopologicalGroup
  discreteHeckeLocalMeasurable discreteHeckeLocalBorel discreteHeckeLocalHaar

local notation "σ" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL

private theorem common_scalar (p : FinitePlace K)
    (χ : SphericalHeckeAlgebra (padicField p) 1 →ₐ[ℂ] ℂ) (a : PlaceGroupPoints K GLG (.inr p)) :
    ∃ c : ℂ, ∀ P : Submodule ℂ H, IsIrreducibleSubrepresentation σ P →
      KPLocalCommutatorsTrivial K (1+1) hGL P →
      HasSphericalHeckeCharacterOn (canonicalL2LocalAction K 1 p) P χ →
      ∀ x ∈ P, σ (ofPlace K GLG (.inr p) a) x = c • x := by
  let e := localGLEquiv K (1+1) (.inr p)
  have : T2Space (FiniteLocalGL K (1+1) p) := (padicField p).canonicalGeneralLinearT2Space (1+1)
  obtain ⟨c, hc⟩ := scalar_of_corner σ (kpLinearPlaceMap K 1 p) (inner_canonicalL2RightAction hGL)
    (sphericalHaar (padicField p) 1) (sphericalOpenSubgroup (padicField p) 1)
    (sphericalOpenSubgroup_isCompact (padicField p) 1) χ (e a)
  refine ⟨c, fun P hp ht hχ x hx => ?_⟩
  have h := hc P hp (ht.commute K (1+1) hGL hp.1 hp.2.2.1) hχ.1 hχ.2 x hx
  change σ (ofPlace K GLG (.inr p) (e.symm (e a))) x = c • x at h
  rwa [MulEquiv.symm_apply_apply] at h

open _root_.Polynomial in
private theorem ordinary_euler (z : Pair) :
    (Eigenvalues.ofTuple z).eulerPolynomial =
      1 - C (RankTwoMoments.trace z) * X + C (det z) * X ^ 2 := by
  rw [Eigenvalues.eulerPolynomial_ofTuple, Fin.prod_univ_two, RankTwoMoments.trace, det,
    map_add, map_mul]
  ring

end RankTwoMoments

open RankTwoMoments Filter Langlands.BaseChange
set_option backward.isDefEq.respectTransparency false in
/-- The cuspidal case follows by support. On the residual fibre the common
spherical character determines all outside translations by scalars. -/
theorem kpOrdinaryPacketMultiplicity : KPOrdinaryPacketMultiplicityStatement := by
  classical
  intro hres K _ _ _ V W π A hA I x y hx s P
  have hu : Subsingleton (↥s) := by
    constructor
    intro i j
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    change P i = P j
    obtain ⟨D, hD⟩ := (hx i.val).2
    rcases kpOrdinaryPacketSupport K V A hA x y (fun l => (hx l).1) D ⟨i, hD⟩ with
      ⟨S, _, he, _⟩ | ⟨h, _⟩
    · exact (he i).trans (he j).symm
    have hp (l : s) : IsIrreducibleSubrepresentation π (P l) := hA _ l.val.val.property
    apply kpOutsideScalarMultiplicity K (1+1) (isConnectedReductive_generalLinear K (Fin (1+1)))
      ((Finset.univ : Finset (InfinitePlace K)).disjSum V) (P i) (P j) (hp i) (hp j)
    rintro (v | p) hw a
    · simp at hw
    let w : W := ⟨p, by simpa using hw⟩
    have hχ (l : s) : eval (padicField p) (x l.val w) = eval (padicField p) (y w) := by
      have hl := l.property w
      have he : Eigenvalues.ofTuple (x l.val w) = Eigenvalues.ofTuple (y w) := by
        apply Eigenvalues.eulerPolynomial_injective
        rw [ordinary_euler, ordinary_euler, hl.1, hl.2]
      rw [RankTwoMoments.eval, RankTwoMoments.eval, he]
    obtain ⟨c, hc⟩ := common_scalar (K := K) p (RankTwoMoments.eval (padicField p) (y w)) a
    have ha (l : s) := hc (P l) (hp l) (hres K (P l) (hp l) (h l))
      (by rw [← hχ l]; exact (hx l.val).1 w)
    exact ⟨c, ha i, ha j⟩
  refine ⟨hu, fun i B => ?_⟩
  rw [tsum_eq_single i]
  exact fun j hj => (hj (hu.elim j i)).elim

end Langlands.KazhdanPatterson
