import Langlands.Covering.KazhdanPatterson.KPRootDataSupportMatrix
import Langlands.Representation.Category.SubquotientLengthTwo

/-! # Weak cuspidal support of each coarse block from one cuspidal datum -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- Every coarse factor has the weak support of the given classes on its refining blocks. -/
def IsKPWeakBlockSupport {r : ℕ} (B : BlockShape r) (S : BlockRefinement B)
    (π : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i))
    (cls : Fin (B.flatten S).length → KPWeakClass hn K H c D ε) : Prop :=
  ∀ i, IsKPWeakCuspidalSupport hn hA K H c D ε (π i)
    (∑ k ∈ Finset.univ.filter (fun k => flattenCoarseLabel B S k = i), {cls k})

set_option maxHeartbeats 8000000 in
/-- An embedding into the induction of one standard cuspidal datum determines the
weak support of every coarse factor separately. The fine tensor realization is retained
so that its factors can be compared after Weyl conjugation. -/
theorem exists_isKPWeakBlockSupport_of_rootEmbedding
    (hmd : ∀ (s : ℕ) (C : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun k => K (C.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (C.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {I J : Finset (Fin (r - 1))} (hJ : J ⊆ I) (hB : 0 < (kpRootShape r I).length)
    (π : ∀ i : Fin (kpRootShape r I).length, KPFamilyRep K H c ε D ((kpRootShape r I).size i))
    (hπ : ∀ i, letI := (D ((kpRootShape r I).size i)).topology; (π i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (kpRootShape r I) (fun i => K ((kpRootShape r I).size i)) H c)
      (𝒢 r) (MonoidHom.id _) ((kpRootShape r I).leviEmbedding F))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (kpRootShape r I))
    (hτ : IsGenuineMetaplecticTensorProduct (kpRootShape r I) n (𝒢 r) hn (D r) ε
      (fun i => K ((kpRootShape r I).size i)) H c m hA
      (fun i => D ((kpRootShape r I).size i)) hB π ω τ)
    (ρ : letI := (D r).topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 r) J))
    (hρ : letI := (D r).topology; ρ.IsIrreducible)
    (hρc : IsKPStandardCuspidal (𝒢 r) (D r) hn J ρ)
    (hsub : letI := (D r).topology
      τ.obj.IsSubrepresentation ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn hJ).obj ρ)) :
    letI := (D r).topology
    let B := kpRootShape r I
    let S := kpLeviRefinementOfSubset hJ
    let C := B.flatten S
    ∃ (m₀ : NormalizedTwoCocycle.MapData
        (blockLeviCocycle C (fun k => K (C.size k)) H c) (𝒢 r) (MonoidHom.id _)
        (C.leviEmbedding F))
      (hC : 0 < C.length)
      (α : ∀ k : Fin C.length, KPFamilyRep K H c ε D (C.size k))
      (hα : ∀ k, letI := (D (C.size k)).topology; (α k).obj.IsIrreducible)
      (ω₀ : Subgroup.center (𝒢 r).Extension →* ℂˣ)
      (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε C),
      X.obj = SmoothRep.pullback
          (kpShapeLeviEquiv (𝒢 r) (D r) J (flatten_kpLeviRefinementOfSubset hJ).symm).symm ρ ∧
      IsGenuineMetaplecticTensorProduct C n (𝒢 r) hn (D r) ε (fun k => K (C.size k)) H c
        m₀ hA (fun k => D (C.size k)) hC α ω₀ X ∧
      IsKPWeakBlockSupport hn K H c D ε hA B S π
        (fun k => kpWeakClassOf hn K H c D ε (α k) (hα k)) := by
  classical
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let B := kpRootShape r I
  let S := kpLeviRefinementOfSubset hJ
  let C := B.flatten S
  have hr : 0 < r := by
    have h := Finset.single_le_sum (f := B.size) (fun i _ => Nat.zero_le (B.size i))
      (Finset.mem_univ ⟨0, hB⟩)
    rw [B.sum_eq] at h
    exact (B.positive ⟨0, hB⟩).trans_le h
  have hS (i : Fin B.length) : 0 < (S i).length :=
    CuspidalSupport.length_pos_of_pos _ (B.positive i)
  have hC : 0 < C.length := CuspidalSupport.length_pos_of_pos _ hr
  obtain ⟨mB, hmB⟩ := hmd r B hr
  choose mS hmS using fun i : Fin B.length => hmd _ (S i) (B.positive i)
  obtain ⟨m₀, hm₀⟩ := hmd r C hr
  have hτB := (isGenuineMetaplecticTensorProduct_iff_of_comparison B n (𝒢 r) hn (D r) ε
    (fun i => K (B.size i)) H c m mB hA (fun i => D (B.size i)) hB π ω τ).mp hτ
  have hflat : kpRootShape r J = C := (flatten_kpLeviRefinementOfSubset hJ).symm
  let e := kpShapeLeviEquiv (𝒢 r) (D r) J hflat
  let X₀ := SmoothRep.pullback e.symm ρ
  have hXirr : X₀.IsIrreducible := (smoothPullback_isIrreducible_iff _ ρ).mpr hρ
  let eS := (kpLeviInduction.{u, u} (𝒢 r) (D r) hn hJ).mapIso
    (SmoothRep.pullbackSymmIso e.symm ρ).symm
  let eR := refinedCoveredInductionKPLeviIso (𝒢 r) (D r) hn B S hJ hflat rfl X₀
  let eRefl := CuspidalSupport.smoothRepPullbackReflIso
    ((refinedCoveredInductionFunctor.{u, u} B S (𝒢 r) (D r) hn).obj X₀)
  obtain ⟨ι, hιinj⟩ := ((hsub.of_iso_right eS).of_iso_right eR.symm).of_iso_right eRefl
  let : τ.obj.representation.IsIrreducible := hτ.1
  let : Nontrivial τ.obj := CuspidalSupport.nontrivial_of_isIrreducible τ.obj.representation
  have hι : ι ≠ 0 := by
    intro h0
    exact LinearMap.ne_zero_of_injective hιinj
      (congrArg (fun f => (SmoothRep.hom f).toLinearMap) h0)
  let instZero := refinedCoveredInduction_preservesZeroMorphisms B S (𝒢 r) (D r) hn
  let adj := refinedCoveredFirstAdjunction B S (𝒢 r) (D r) hn
  let q := (adj.homEquiv τ.obj X₀).symm ι
  have hq : q ≠ 0 := by
    intro h0
    apply hι
    have h : ι = adj.homEquiv τ.obj X₀ q := ((adj.homEquiv τ.obj X₀).apply_symm_apply ι).symm
    rw [h, h0, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  let : X₀.representation.IsIrreducible := hXirr
  have hqs : Function.Surjective (SmoothRep.hom q) :=
    (Representation.IsIrreducible.surjective_or_eq_zero (SmoothRep.hom q)).resolve_right
      (fun h => hq (congrArg SmoothRep.ofHom h))
  let X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε C :=
    ⟨X₀, GenuineSmoothRep.property_of_surjective _ ε q hqs
      (genuineSmoothProperty_refinedCoveredFineJacquet (𝒢 r) (D r) hn ε B S τ)⟩
  have hXc : IsKPLeviQuasicuspidal (𝒢 r) (D r) hn C X.obj.representation :=
    isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape (𝒢 r) (D r) hn J hflat X₀
      (IsKPStandardCuspidal.of_iso (𝒢 r) (D r) hn (SmoothRep.pullbackSymmIso e.symm ρ).symm hρc)
  obtain ⟨α, hα, ω₀, hX, hsupports⟩ :=
    isKPWeakCuspidalSupport_of_refinedCoveredInduction B S K hn H c ε D mB hB π τ
      mS m₀ hS hC hmB hmS hm₀ ω hτB hπ
      (fun i => kpNormalizedJacquet_hasFiniteLength_of_isIrreducible _ (D _) hn ε (S i) (π i)
        (hπ i))
      (fun i => leviPreimage_isAdmissible_of_isIrreducible _ (D _) hn (S i))
      X hXirr (leviPreimage_isAdmissible_of_isIrreducible (𝒢 r) (D r) hn C X.obj hXirr) hXc ι hι
  refine ⟨m₀, hC, α, hα, ω₀, X, rfl, hX, fun i => ?_⟩
  rw [sum_filter_flattenCoarseLabel_eq_map]
  have heq : ∀ j : Fin (S i).length,
      kpWeakClassOf hn K H c D ε (nestedRankRep B S K H c ε D α i j)
        (isIrreducible_nestedRankRep B S K H c ε D α hα i j) =
      kpWeakClassOf hn K H c D ε (α (B.flattenBlockEquiv S ⟨i, j⟩)) (hα _) :=
    fun j => kpWeakClassOf_eq_of_heq hn K H c D ε
      (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩).symm
      (nestedRankRep_heq B S K H c ε D α i j) _ _
  exact (Multiset.map_congr rfl (fun j _ => heq j)) ▸ hsupports i

end Langlands.KazhdanPatterson
