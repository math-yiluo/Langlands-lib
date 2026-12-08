import Langlands.Covering.KazhdanPatterson.KPBlockSupportFromCuspidalDatum
import Langlands.Covering.KazhdanPatterson.KPGeometricGradeCuspidalData
import Langlands.Representation.Aubert.General.ConjugationComposition

/-! # Weak cuspidal support across two covered Levis -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement blockIndex)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor conjugationMembership_inv conjugationMembership_mul
  conjugationDataIsoSymm conjugationDataIsoTrans)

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

/-- Weak classes on a fine source shape give the weak support of each source and
target factor. The Weyl permutation sends an entire fine block into its target block. -/
def IsKPWeakCuspidalFlow {r : ℕ} (B C : BlockShape r) (S : BlockRefinement B)
    (w : Equiv.Perm (Fin r))
    (π : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i))
    (π' : ∀ j : Fin C.length, KPFamilyRep K H c ε D (C.size j))
    (cls : Fin (B.flatten S).length → KPWeakClass hn K H c D ε)
    (dst : Fin (B.flatten S).length → Fin C.length) : Prop :=
  IsKPWeakBlockSupport hn K H c D ε hA B S π cls ∧
    (∀ k, (cls k).1 = (B.flatten S).size k) ∧
    (∀ k (a : Fin ((B.flatten S).size k)), blockIndex C (w ((B.flatten S).index k a)) = dst k) ∧
    ∀ j, IsKPWeakCuspidalSupport hn hA K H c D ε (π' j)
      (∑ k ∈ Finset.univ.filter (fun k => dst k = j), {cls k})

set_option maxHeartbeats 8000000 in
/-- A standard cuspidal datum for a source tensor, whose Weyl conjugate induces a
representation containing the target tensor as a subquotient, supplies a weak cuspidal
flow of the two tensors. -/
theorem exists_isKPWeakCuspidalFlow_of_rootData
    (hmd : ∀ (s : ℕ) (T : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle T (fun k => K (T.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (T.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {I I' : Finset (Fin (r - 1))}
    (hB : 0 < (kpRootShape r I).length) (hC : 0 < (kpRootShape r I').length)
    (π : ∀ i : Fin (kpRootShape r I).length, KPFamilyRep K H c ε D ((kpRootShape r I).size i))
    (π' : ∀ j : Fin (kpRootShape r I').length, KPFamilyRep K H c ε D ((kpRootShape r I').size j))
    (hπ : ∀ i, letI := (D ((kpRootShape r I).size i)).topology; (π i).obj.IsIrreducible)
    (hπ' : ∀ j, letI := (D ((kpRootShape r I').size j)).topology; (π' j).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (kpRootShape r I) (fun i => K ((kpRootShape r I).size i)) H c)
      (𝒢 r) (MonoidHom.id _) ((kpRootShape r I).leviEmbedding F))
    (m' : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (kpRootShape r I') (fun j => K ((kpRootShape r I').size j)) H c)
      (𝒢 r) (MonoidHom.id _) ((kpRootShape r I').leviEmbedding F))
    (ω ω' : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (kpRootShape r I))
    (τ' : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (kpRootShape r I'))
    (hτ : IsGenuineMetaplecticTensorProduct (kpRootShape r I) n (𝒢 r) hn (D r) ε
      (fun i => K ((kpRootShape r I).size i)) H c m hA
      (fun i => D ((kpRootShape r I).size i)) hB π ω τ)
    (hτ' : IsGenuineMetaplecticTensorProduct (kpRootShape r I') n (𝒢 r) hn (D r) ε
      (fun j => K ((kpRootShape r I').size j)) H c m' hA
      (fun j => D ((kpRootShape r I').size j)) hC π' ω' τ')
    {J J' : Finset (Fin (r - 1))} (hJ : J ⊆ I) (hJ' : J' ⊆ I')
    (ρ : letI := (D r).topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 r) J))
    (hρ : letI := (D r).topology; ρ.IsIrreducible)
    (hρc : IsKPStandardCuspidal (𝒢 r) (D r) hn J ρ)
    (hsub : letI := (D r).topology
      τ.obj.IsSubrepresentation ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn hJ).obj ρ))
    {w : Equiv.Perm (Fin r)} (g : (𝒢 r).Extension)
    (hgw : projection (𝒢 r) g = GeneralLinear.permutation r F w)
    (hg : ∀ x : (𝒢 r).Extension,
      x ∈ kpStandardLevi (𝒢 r) J' ↔ g⁻¹ * x * g ∈ kpStandardLevi (𝒢 r) J)
    (hsq : letI := (D r).topology
      τ'.obj.IsSubquotient ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn hJ').obj
        ((conjugationFunctor g hg).obj ρ))) :
    ∃ cls dst, IsKPWeakCuspidalFlow hn K H c D ε hA
      (kpRootShape r I) (kpRootShape r I') (kpLeviRefinementOfSubset hJ) w π π' cls dst := by
  classical
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  let B := kpRootShape r I
  let C := kpRootShape r I'
  let S := kpLeviRefinementOfSubset hJ
  let P := B.flatten S
  let ρ' := (conjugationFunctor g hg).obj ρ
  have hρ' : ρ'.IsIrreducible := (smoothPullback_isIrreducible_iff _ ρ).mpr hρ
  have hρ'c : IsKPStandardCuspidal (𝒢 r) (D r) hn J' ρ' :=
    IsKPStandardCuspidal.of_conjugate (𝒢 r) (D r) hn kpLeviParabolicGeometry
      kpLeviParabolicStages kpLeviCuspidalGeometricLemma (Finset.subset_univ J)
      (Finset.subset_univ J') ρ ρ' hρc g (by rw [kpStandardLevi_univ]; trivial) ⟨w, hgw⟩ hg
      ⟨Iso.refl _⟩
  let thy := kpLeviCuspidalTheory F r n (𝒢 r) (D r) hn I'
  obtain ⟨L, hL, η, hη, hηc, hsub'⟩ := thy.1 τ'.obj hτ'.1
  obtain ⟨x, hx, ⟨v, hxv⟩, hconj, ⟨ex⟩⟩ :=
    thy.2.2.1 L J' hL hJ' η ρ' τ'.obj hη hηc hρ' hρ'c hτ'.1 hsub'.isSubquotient hsq
  obtain ⟨mP, hP, α, hα, ωP, X, hXeq, hX, hrows⟩ :=
    exists_isKPWeakBlockSupport_of_rootEmbedding hn K H c D ε hA hmd hJ hB π hπ m ω τ hτ ρ hρ hρc hsub
  obtain ⟨mQ, hQ, β, hβ, ωQ, Y, hYeq, hY, hcols⟩ :=
    exists_isKPWeakBlockSupport_of_rootEmbedding hn K H c D ε hA hmd hL hC π' hπ' m' ω' τ' hτ'
      η hη hηc hsub'
  let T := kpLeviRefinementOfSubset hL
  let Q := C.flatten T
  have hv : v ∈ Geometric.blockWeyl C := by
    have h : projection (𝒢 r) x ∈ C.leviSubgroup F := hx
    rw [hxv] at h
    exact (CuspidalSupport.permutation_mem_levi_iff C v).mp h
  let y := x⁻¹ * g
  let p := v⁻¹ * w
  have hyp : projection (𝒢 r) y = GeneralLinear.permutation r F p := by
    simp only [y, p, map_mul, map_inv, hgw, hxv]
  let hy := conjugationMembership_mul g x⁻¹ hg (conjugationMembership_inv x hconj)
  have hP' : kpRootShape r J = P := (flatten_kpLeviRefinementOfSubset hJ).symm
  have hQ' : kpRootShape r L = Q := (flatten_kpLeviRefinementOfSubset hL).symm
  have hy' : ∀ a : (𝒢 r).Extension, a ∈ leviPreimage Q (𝒢 r) ↔
      y⁻¹ * a * y ∈ leviPreimage P (𝒢 r) := by
    rw [← hP', ← hQ']
    exact hy
  have hp : CuspidalSupport.ConjugatesLevi (F := F) P Q p := by
    rw [← hP', ← hQ']
    exact conjugatesLevi_of_conj_mem_iff (𝒢 r) hyp hy
  let er : η ≅ (conjugationFunctor y hy).obj ρ :=
    conjugationDataIsoTrans g x⁻¹ hg (conjugationMembership_inv x hconj)
      (Iso.refl _) (conjugationDataIsoSymm x hconj ex)
  have eXY : (conjugationFunctor y hy').obj X.obj ≅ Y.obj :=
    (conjugationFunctor y hy').mapIso (eqToIso hXeq) ≪≫
      conjugationPullbackShapeIso (𝒢 r) (D r) hP' hQ' y hy hy' ρ ≪≫
      (SmoothRep.pullbackFunctor (kpShapeLeviEquiv (𝒢 r) (D r) L hQ').symm).mapIso er.symm ≪≫
      (eqToIso hYeq).symm
  let cls (k : Fin P.length) := kpWeakClassOf hn K H c D ε (α k) (hα k)
  let cls' (l : Fin Q.length) := kpWeakClassOf hn K H c D ε (β l) (hβ l)
  let f := CuspidalSupport.blockEquiv hp
  let dst (k : Fin P.length) := flattenCoarseLabel C T (f k)
  have heq (k : Fin P.length) : cls k = cls' (f k) :=
    kpWeakClassOf_eq_of_conjugate hn K H c D ε hA P Q mP mQ hP hQ hp y hyp hy'
      α β hα hβ ωP ωQ X Y hX hY eXY k
  refine ⟨cls, dst, hrows, fun k => rfl, ?_, ?_⟩
  · intro k a
    have h : blockIndex Q (p (P.index k a)) = f k := by
      rw [CuspidalSupport.blockIndex_apply_eq_blockMap hp, Geometric.blockIndex_index]
      rfl
    have hw : w (P.index k a) = v (p (P.index k a)) := by
      simp [p]
    rw [hw, hv, blockIndex_eq_flattenCoarseLabel C T, h]
  · intro j
    have h := sum_filter_singleton_equiv f dst (flattenCoarseLabel C T) (fun _ => rfl)
      cls cls' (fun k => (heq k).symm) (fun d => d = j)
    rw [h]
    exact hcols j

set_option maxHeartbeats 8000000 in
/-- An irreducible tensor subquotient of a geometric grade receives a weak cuspidal
flow from the inducing tensor. The fine source roots lie in the Jacquet roots of
the grade. -/
theorem exists_isKPWeakCuspidalFlow_of_isSubquotient_kpGeometricGrade
    (hmd : ∀ (s : ℕ) (T : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle T (fun k => K (T.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (T.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {I I' Iw Jw : Finset (Fin (r - 1))}
    (hB : 0 < (kpRootShape r I).length) (hC : 0 < (kpRootShape r I').length)
    (π : ∀ i : Fin (kpRootShape r I).length, KPFamilyRep K H c ε D ((kpRootShape r I).size i))
    (π' : ∀ j : Fin (kpRootShape r I').length, KPFamilyRep K H c ε D ((kpRootShape r I').size j))
    (hπ : ∀ i, letI := (D ((kpRootShape r I).size i)).topology; (π i).obj.IsIrreducible)
    (hπ' : ∀ j, letI := (D ((kpRootShape r I').size j)).topology; (π' j).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (kpRootShape r I) (fun i => K ((kpRootShape r I).size i)) H c)
      (𝒢 r) (MonoidHom.id _) ((kpRootShape r I).leviEmbedding F))
    (m' : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (kpRootShape r I') (fun j => K ((kpRootShape r I').size j)) H c)
      (𝒢 r) (MonoidHom.id _) ((kpRootShape r I').leviEmbedding F))
    (ω ω' : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (kpRootShape r I))
    (τ' : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (kpRootShape r I'))
    (hτ : IsGenuineMetaplecticTensorProduct (kpRootShape r I) n (𝒢 r) hn (D r) ε
      (fun i => K ((kpRootShape r I).size i)) H c m hA
      (fun i => D ((kpRootShape r I).size i)) hB π ω τ)
    (hτ' : IsGenuineMetaplecticTensorProduct (kpRootShape r I') n (𝒢 r) hn (D r) ε
      (fun j => K ((kpRootShape r I').size j)) H c m' hA
      (fun j => D ((kpRootShape r I').size j)) hC π' ω' τ')
    (hIw : Iw ⊆ I) (hJw : Jw ⊆ I') {w : Equiv.Perm (Fin r)}
    (hw : Geometric.IsMinimalRepresentative (kpRootShape r I) (kpRootShape r I') w)
    (g : (𝒢 r).Extension) (hgw : projection (𝒢 r) g = GeneralLinear.permutation r F w)
    (hg : ∀ x : (𝒢 r).Extension,
      x ∈ kpStandardLevi (𝒢 r) Jw ↔ g⁻¹ * x * g ∈ kpStandardLevi (𝒢 r) Iw)
    (hsq : letI := (D r).topology
      τ'.obj.IsSubquotient ((kpLeviInduction.{u, u} (𝒢 r) (D r) hn hJw).obj
        ((conjugationFunctor g hg).obj ((kpLeviJacquet.{u, u} (𝒢 r) (D r) hn hIw).obj τ.obj)))) :
    ∃ (J : Finset (Fin (r - 1))) (hJ : J ⊆ Iw), ∃ cls dst,
      IsKPWeakCuspidalFlow hn K H c D ε hA
        (kpRootShape r I) (kpRootShape r I') (kpLeviRefinementOfSubset (hJ.trans hIw)) w
        π π' cls dst := by
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  obtain ⟨J, hJ, ρ, hρ, hρc, hsub, hw₀, hsb, hsq'⟩ :=
    exists_cuspidalData_of_isSubquotient_kpGeometricGrade (𝒢 r) (D r) hn hIw hJw
      hw g hgw hg τ.obj τ'.obj hτ.1 hτ'.1 hsq
  obtain ⟨cls, dst, hflow⟩ :=
    exists_isKPWeakCuspidalFlow_of_rootData hn K H c D ε hA hmd hB hC π π' hπ hπ' m m'
      ω ω' τ τ' hτ hτ' (hJ.trans hIw) ((conjugateRoots_subset hsb).trans hJw) ρ hρ hρc hsub
      g hgw (mem_kpStandardLevi_conjugateRoots_iff (𝒢 r) hw₀ hsb hgw) hsq'
  exact ⟨J, hJ, cls, dst, hflow⟩

end Langlands.KazhdanPatterson
