import Langlands.Covering.KazhdanPatterson.KPUniformSocleExclusion
import Langlands.Covering.KazhdanPatterson.KPSegmentExtremalEigenspace
import Langlands.Representation.Category.SubrepresentationSums

/-! # The uniform Jacquet module of the strong socle of a cuspidal induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General CentralEigenspaceSplitting
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open SegmentFullJacquet (adjacentSwap)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

set_option maxHeartbeats 4000000 in
/-- The uniform Jacquet module of the strong socle of the induction of an irreducible cuspidal
representation `A` of the uniform covered Levi is `A`, provided a central element `z` of that
Levi separates all block-permutation words, for each adjacent merge an element `y k` of the Levi
commuting with the merged Levi separates words up to the corresponding transposition, and each
relative induction of `A` to an adjacent merge is reducible. -/
theorem kpUniformSocle_jacquet_nonempty_equiv
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : letI := D.topology; A.IsIrreducible) (hCus : IsKPStandardCuspidal σ D hn I A)
    (z : kpStandardLevi σ I) (hz : ∀ g, z * g = g * z)
    (f : Equiv.Perm (Fin m) → ℂ) (hf : Function.Injective f)
    (hfz : letI := D.topology; ∀ e v, (kpUniformWord hd σ D A e).representation z v = f e • v)
    (y : ∀ k, k + 1 < m → kpStandardLevi σ I)
    (hy : ∀ k (hk : k + 1 < m) (g : kpStandardLevi σ
        (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge B k hk))),
      Subgroup.inclusion (kpStandardLevi_mono σ (kpUniform_roots_subset_adjacentMerge hd hk))
          (y k hk) * g =
        g * Subgroup.inclusion (kpStandardLevi_mono σ (kpUniform_roots_subset_adjacentMerge hd hk))
          (y k hk))
    (gk : ∀ k, k + 1 < m → Equiv.Perm (Fin m) → ℂ)
    (hgy : letI := D.topology; ∀ k (hk : k + 1 < m) e v,
      (kpUniformWord hd σ D A e).representation (y k hk) v = gk k hk e • v)
    (hgswap : ∀ k (hk : k + 1 < m) e, gk k hk (e * adjacentSwap k hk) = gk k hk e)
    (hgsep : ∀ k (hk : k + 1 < m) e e', gk k hk e = gk k hk e' →
      e' = e ∨ e' = e * adjacentSwap k hk)
    (hred : letI := D.topology; ∀ k (hk : k + 1 < m),
      ¬ ((kpLeviInduction σ D hn (kpUniform_roots_subset_adjacentMerge hd hk)).obj A).IsIrreducible)
    (Z : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hZ : letI := D.topology; Classification.IsIrreducibleSocle
      ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj A).representation Z.representation) :
    letI := D.topology
    Nonempty (((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj Z).representation.Equiv
      A.representation) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let P := (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A
  let RU := kpLeviJacquet σ D hn (Finset.subset_univ I)
  obtain ⟨hZirr, j, hj, -⟩ := id hZ
  let j' : Z ⟶ P := SmoothRep.ofHom j
  -- the fine filtration of the uniform Jacquet module of the induction
  obtain ⟨l, s, ρ, hs⟩ :=
    kpUniformSelfJacquetFullFiltration hd σ D hn kpLeviCuspidalGeometricLemma A hCus
  let dd : Fin l → ℂ := fun i => f (ρ i)
  have hdd : Function.Injective dd := hf.comp ρ.injective
  have hgrade : ∀ i v, (s.gradedRepresentation i).ρ z v = dd i • v := by
    intro i v
    obtain ⟨φ⟩ := hs i
    exact apply_eq_smul_of_equiv (SmoothRep.equivOfIso φ) z (dd i) (hfz (ρ i)) v
  have hsimple : s.HasSimpleFactors := by
    intro i
    obtain ⟨φ⟩ := hs i
    exact (isIrreducible_iff_of_equiv (SmoothRep.equivOfIso φ)).mpr
      (kpUniformWord_isIrreducible hd σ D A hA (ρ i))
  let jR := SmoothRep.hom (RU.map j')
  have hjR : Function.Injective jR := Derivative.LevelCalculus.map_injective_of_exact
    (kpLeviJacquet_isExact σ D hn (Finset.subset_univ I)) j' hj
  have hY : Nontrivial (RU.obj Z) := by
    obtain ⟨g, hg⟩ := kpLeviJacquet_hasInducingQuotient σ D hn (Finset.subset_univ I) A hA Z hZirr
      j' hj
    have hAnt : Nontrivial A := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hA
    exact @Function.Surjective.nontrivial _ _ hAnt _ hg
  -- from eigenspaces to occurrences and back
  have hO1 : ∀ q, eigenSubrep (RU.obj P).representation z hz (dd (ρ.symm q)) ≤ jR.range →
      SmoothRep.IsSubrepresentation (kpUniformWord hd σ D A q) (RU.obj Z) := by
    intro q hle
    obtain ⟨φ⟩ := hs (ρ.symm q)
    rw [Equiv.apply_symm_apply] at φ
    let eE := eigenEquivGraded s z hz dd hdd hgrade (ρ.symm q)
    let eR := CuspidalSupport.injectionRangeEquiv (RU.obj P) (RU.obj Z) jR hjR
    let incl := SmoothRep.hom (SmoothRep.subrepresentationInclusion hle)
    refine ⟨SmoothRep.ofHom (eR.symm.toIntertwiningMap.comp (incl.comp
      (eE.symm.toIntertwiningMap.comp (SmoothRep.equivOfIso φ).symm.toIntertwiningMap))), ?_⟩
    exact eR.symm.toLinearEquiv.injective.comp
      ((SmoothRep.subrepresentationInclusion_injective hle).comp
        (eE.symm.toLinearEquiv.injective.comp (SmoothRep.equivOfIso φ).symm.toLinearEquiv.injective))
  have hO2 : ∀ q, SmoothRep.IsSubrepresentation (kpUniformWord hd σ D A q) (RU.obj Z) →
      eigenSubrep (RU.obj P).representation z hz (dd (ρ.symm q)) ≤ jR.range := by
    rintro q ⟨ψ, hψ⟩
    obtain ⟨u, hu⟩ := exists_ne_zero_of_isIrreducible (kpUniformWord_isIrreducible hd σ D A hA q)
    have hzu : (kpUniformWord hd σ D A q).representation z u = dd (ρ.symm q) • u := by
      rw [hfz]
      simp only [dd, Equiv.apply_symm_apply]
    have hle := eigenSubrep_le_range_of_eigenvector s z hz dd hdd hgrade hsimple
      (jR.comp (SmoothRep.hom ψ)) (hjR.comp hψ) (ρ.symm q) u hu hzu
    refine hle.trans fun v hv => ?_
    obtain ⟨x, rfl⟩ := (Representation.IntertwiningMap.mem_range _ _ _ v).mp hv
    exact (Representation.IntertwiningMap.mem_range _ _ jR _).mpr ⟨SmoothRep.hom ψ x, rfl⟩
  have hss : ∀ k (hk : k + 1 < m), adjacentSwap k hk * adjacentSwap k hk = 1 :=
    fun _ _ => Equiv.swap_mul_self _ _
  have hclosed : ∀ q, eigenSubrep (RU.obj P).representation z hz (dd (ρ.symm q)) ≤ jR.range →
      ∀ k (hk : k + 1 < m), q ⟨k + 1, hk⟩ < q ⟨k, by omega⟩ →
      eigenSubrep (RU.obj P).representation z hz (dd (ρ.symm (q * adjacentSwap k hk))) ≤
        jR.range := by
    intro q hq k hk hlt
    apply hO2
    have hocc : SmoothRep.IsSubrepresentation
        (kpUniformWord hd σ D A (q * adjacentSwap k hk * adjacentSwap k hk)) (RU.obj Z) := by
      rw [mul_assoc, hss k hk, mul_one]
      exact hO1 q hq
    have hinc : (q * adjacentSwap k hk) ⟨k, by omega⟩ < (q * adjacentSwap k hk) ⟨k + 1, hk⟩ := by
      simpa only [adjacentSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] using hlt
    exact kpUniformWord_occurs_of_adjacent_descent hd σ D hn hk A hA hCus z hz f hf hfz
      (y k hk) (hy k hk) (gk k hk) (hgy k hk) (hgswap k hk) (hgsep k hk) Z j' hj
      (q * adjacentSwap k hk) hinc hocc
  have hexclude : ∀ k (hk : k + 1 < m),
      ¬ eigenSubrep (RU.obj P).representation z hz (dd (ρ.symm (adjacentSwap k hk))) ≤
        jR.range := fun k hk hle =>
    kpUniformSocle_not_occurs_adjacentSwap hd σ D hn hk A hA hCus z f hf hfz (y k hk) (hy k hk)
      (gk k hk) (hgy k hk) (hgswap k hk) (hgsep k hk) (hred k hk) Z hZ
      (hO1 _ hle)
  let e := equivOfAscendingJacquetSupport s dd z hz hdd hgrade hsimple jR hjR hY ρ hclosed hexclude
  obtain ⟨φ⟩ := hs (ρ.symm 1)
  rw [Equiv.apply_symm_apply] at φ
  exact ⟨e.trans ((SmoothRep.equivOfIso φ).trans
    (SmoothRep.equivOfIso (kpUniformWordOneIso hd σ D A)))⟩

end Langlands.KazhdanPatterson
