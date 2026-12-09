import Langlands.Covering.CentralCoverIntertwiningDifferenceCompactChange
import Langlands.Covering.CentralCoverIntertwiningDifferenceRationalTransport
import Langlands.Covering.CentralCoverIntertwiningWeakContinuationReduction
import Langlands.Global.IntertwiningDifference.DifferenceProof
import Langlands.Global.FinitePlaceIwasawaProof

/-! # The covering difference-polynomial identity from split-component finiteness -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

/-- Covering split-component finiteness implies the regular-region covering
difference-polynomial identity of Bernstein–Lapid, §8.5. -/
def CoverIntertwiningDifferenceReductionStatement : Prop :=
  CoverConstantTermSplitComponentFinitenessStatement.{u, v} →
    CoverIntertwiningConstantTermDifferenceStatement.{u, v}

theorem coverIntertwiningConstantTermDifference_of_splitComponentFiniteness :
    CoverIntertwiningDifferenceReductionStatement.{u, v} := by
  intro hExp F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ π' w c
    hG hU hQ hV hl' hmulQ hπ' hW E _ _ _ π σ jU jV hπ hσ hjU hjV
    K hK hQK N d rho hsmooth hcalc φ hmax hrho hφ
  classical
  have hi := r.isCompatible.maximalSplit
  have hν := r.isCompatible.generic
  have hl := r.isCompatible.levi
  have hord := standardParabolicOrder F G hG r.data.T r.data.i hi r.data.ν hν
  obtain ⟨s, J', ζ', hζ', hq₁, hlq₁, -, -⟩ := parabolicLeviStandardConjugatingPoint
    parabolicDynamic dynamicGeometricUnipotentRadical smoothMaximalSplitTorusConjugacy hG hi
    (relativeRootSystem F G hG r.data.T r.data.i hi) hν q l' hQ hl'
  let q₁ := q ≫ (G.innerIso s).hom
  let : IsIso (G.innerIso s).hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso (G.innerIso s))).hom)
  let : IsClosedImmersion q₁.hom.hom.left := by
    change IsClosedImmersion (q.hom.hom.left ≫ (G.innerIso s).hom.hom.hom.left)
    infer_instance
  let : IsClosedImmersion (iV ≫ q₁).hom.hom.left := by
    change IsClosedImmersion ((iV ≫ q).hom.hom.left ≫ (G.innerIso s).hom.hom.hom.left)
    infer_instance
  have hQ₁ : IsParabolicSubgroup q₁ := hQ.comp_iso (G.innerIso s)
  obtain ⟨jV₁, hjV₁, -⟩ := hπ.existsUnique_parabolicUnipotentLift hσ hQ₁ hV
  have hφU (n : parabolicUnipotentImage F p iU) (e : E) : φ (jU n * e) = φ e :=
    hφ.1 _ (Subgroup.mem_sup_left ⟨n, rfl⟩) e
  obtain ⟨hW₁, hQ₁K, -, -⟩ := coverIntertwiningConjugateTarget F G P M U Q M' V p iU l q iV l'
    π' w s c hW hU hV.1.isUnipotent E π σ jU jV jV₁ hπ hσ hjU hjV hjV₁ K hK hQK φ hφU
  have hlpC : IsClosedSubgroup (l ≫ p) :=
    hl.isClosedSubgroup.comp (inferInstance : IsClosedImmersion p.hom.hom.left)
  have hlqC : IsClosedSubgroup (l' ≫ q₁) :=
    hl'.isClosedSubgroup.comp (inferInstance : IsClosedImmersion q₁.hom.hom.left)
  obtain ⟨z, hz⟩ := hW₁.exists_mul_levi_mem_normalizerPoints hi hl hlpC r.isCompatible.levi_eq
    hlqC hlq₁
  let n : normalizerPoints r.data.i := ⟨s * w * (z ≫ (l ≫ p).hom.hom), hz⟩
  let c₁ := c ≫ (M.innerIso z).inv
  have hW₂ : IsWeylConjugation p l q₁ l' n.val c₁ := hW₁.mul_right_levi z
  have hJ' : J' ⊆ simpleRelativeRoots r.data.i r.data.ν := hζ'.1
  have := r.finite_simpleRoots.to_subtype
  let Qf : Finset (SimpleRoot r.data.i r.data.ν) :=
    (Set.toFinite {α : SimpleRoot r.data.i r.data.ν | α.val ∈ J'}).toFinset
  have hI (α : SimpleRoot r.data.i r.data.ν) : α ∈ Qf ↔ α.val ∈ J' := by
    simp only [Qf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hQf : rootSet r.data.i r.data.ν Qf = J' := by
    ext α
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact (hI β).mp hβ
    · intro hα
      exact ⟨⟨α, hJ' hα⟩, (hI _).mpr hα, rfl⟩
  have hq₁' : SubgroupFunctor.range q₁ =
      standardParabolic r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf) := by
    rw [hQf]
    exact hq₁
  have hlq₁' : SubgroupFunctor.range (l' ≫ q₁) =
      standardLevi r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf) := by
    rw [hQf]
    exact hlq₁
  have hstr := Standard.parabolicStructure r.data.i r.data.ν hG hi hν ∅ (Set.empty_subset _)
  let : IsClosedImmersion (Standard.parabolicHom r.data.i r.data.ν ∅).hom.hom.left :=
    hstr.1.isClosedSubgroup
  let : IsAffine (Standard.parabolicScheme r.data.i r.data.ν ∅).X.left :=
    isAffine_of_isAffineHom (Standard.parabolicHom r.data.i r.data.ν ∅).hom.hom.left
  obtain ⟨L, hmaxL, hL₀, hinf⟩ := exists_iwasawaCompact_infinite_eq
    FinitePlaceGroupPoints.parabolicIwasawaStatement hG
    (Standard.parabolicHom r.data.i r.data.ν ∅) hstr.1
    (Standard.leviToParabolic r.data.i r.data.ν ∅) hstr.2.1 hmax
  have hrange₀ : SubgroupFunctor.range (Standard.parabolicHom r.data.i r.data.ν ∅) =
      standardParabolic r.data.i r.data.ν ∅ :=
    (Standard.isRepresentedBy_parabolicHom r.data.i r.data.ν ∅).2
  have hLp : IsIwasawaCompact p L := hL₀.of_range_le (by
    rw [hrange₀, r.isCompatible.parabolic_eq]
    exact ((hord.1 ∅ r.data.J (Set.empty_subset _) r.isCompatible.subset_simpleRoots).1).mp
      (Set.empty_subset _))
  have hLq : IsIwasawaCompact q₁ L := hL₀.of_range_le (by
    rw [hrange₀, hq₁]
    exact ((hord.1 ∅ J' (Set.empty_subset _) hJ').1).mp (Set.empty_subset _))
  have hDC₁ := coverDifference_of_compactChange F G P M U Q M' V A p iU l a r hA hT q₁ iV π' n.val c₁
    hG hU hV K L hK hLp hQ₁K hLq hmax hmaxL hinf E π σ jU jV₁ hπ hσ hjU hjV₁ rho hsmooth hcalc
    φ hφ (fun ψ hψ => coverDifference_of_standard_family hExp r hA hT π' n c₁ hG hU hQ₁ hV hl' hmulQ
      hπ' hW₂ Qf hq₁' hlq₁' π σ hπ hσ jU jV₁ hjU hjV₁ L hLp hLq hL₀ hmaxL rho hsmooth hcalc hrho ψ hψ)
  have hDC₂ := CoverDifferenceConclusion.of_rightLevi r hA hT π' (s * w) c z hW₁ hl hU hσ hjU
    hK hQ₁K hφ.1 hDC₁
  obtain ⟨b, f, k, root, -, hdiff, hsep, R, hR⟩ :=
    coverDifference_of_conjugate_target F G P M U Q M' V A p iU l a r hA hT q iV l' π' w s c
      hW hl hU hV.1.isUnipotent E π σ jU jV jV₁ hπ hσ hjU hjV hjV₁ K hK hQK hQ₁K φ hφ.1 hDC₂
  exact ⟨b, f, k, root, hdiff, hsep, R, hR⟩

end Langlands.Covering.CentralCover
