import Langlands.Global.IntertwiningDifference.StandardCase
import Langlands.Global.IntertwiningDifference.CompactChange
import Langlands.Global.IntertwiningDifference.GoodCompact
import Langlands.Global.IntertwiningDifference.WeylRepresentative
import Langlands.Global.AdelicGoodPositionIwasawaCompactProof
import Langlands.Global.AdelicIntertwiningRightLeviRepresentative
import Langlands.GroupScheme.Rational.ParabolicLeviStandardConjugation
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof

/-! # The difference operator of Bernstein–Lapid §8.5 -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

/-- Bernstein–Lapid §8.5: `IntertwiningConstantTermDifferenceStatement` follows from the
constant-term formula (6.17), the finiteness of constant terms under the positive split component,
and the existence of Iwasawa compacts at the finite places, all three taken as hypotheses. -/
theorem intertwiningConstantTermDifference_of
    (hCT : EisensteinConstantTermStatement.{u})
    (hExp : ConstantTermSplitComponentFinitenessStatement.{u})
    (hfin : FinitePlaceGroupPoints.ParabolicIwasawaStatement.{u}) :
    IntertwiningConstantTermDifferenceStatement.{u} := by
  intro F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ π' w c
    hG hU hQ hV hl' hmulQ hπ' hW K hK hK' N d rho hsmooth hcalc φ hmax hrho hφ
  classical
  have hi := r.isCompatible.maximalSplit
  have hν := r.isCompatible.generic
  have hl := r.isCompatible.levi
  have hord := standardParabolicOrder F G hG r.data.T r.data.i hi r.data.ν hν
  -- the target parabolic and its Levi are conjugate to standard ones
  obtain ⟨s, J', ζ', hζ', hq₁, hlq₁, -, -⟩ := parabolicLeviStandardConjugatingPoint
    parabolicDynamic dynamicGeometricUnipotentRadical smoothMaximalSplitTorusConjugacy hG hi
    (relativeRootSystem F G hG r.data.T r.data.i hi) hν q l' hQ hl'
  have : IsIso (G.innerIso s).hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso (G.innerIso s))).hom)
  have : IsClosedImmersion (q ≫ (G.innerIso s).hom).hom.hom.left := by
    change IsClosedImmersion (q.hom.hom.left ≫ (G.innerIso s).hom.hom.hom.left)
    infer_instance
  have : IsClosedImmersion (iV ≫ q ≫ (G.innerIso s).hom).hom.hom.left := by
    change IsClosedImmersion ((iV ≫ q).hom.hom.left ≫ (G.innerIso s).hom.hom.hom.left)
    infer_instance
  -- the conjugated target and the representative `s w`
  obtain ⟨hW₁, hK'₁, hop₁⟩ := intertwiningConjugateTarget F G P M U Q M' V p iU l q iV l' π' w s
    c hW hU.1.isUnipotent K hK hK' φ (fun x hx g => hφ.1 x (Subgroup.mem_sup_left hx) g)
  obtain ⟨hK'₂, hheight⟩ := eisensteinConjugateParabolicHeight F G Q q s K hK'
  -- a representative normalizing the maximal split torus
  have hlpC : IsClosedSubgroup (l ≫ p) :=
    hl.isClosedSubgroup.comp (show IsClosedImmersion p.hom.hom.left from inferInstance)
  have hlqC : IsClosedSubgroup (l' ≫ q ≫ (G.innerIso s).hom) :=
    hl'.isClosedSubgroup.comp
      (show IsClosedImmersion (q ≫ (G.innerIso s).hom).hom.hom.left from inferInstance)
  obtain ⟨z, hz⟩ := hW₁.exists_mul_levi_mem_normalizerPoints hi hl hlpC r.isCompatible.levi_eq
    hlqC hlq₁
  let n : normalizerPoints r.data.i := ⟨s * w * (z ≫ (l ≫ p).hom.hom), hz⟩
  obtain ⟨hW₂, hparam, hop₂⟩ := intertwiningRightLeviRepresentative F G P M U Q M' V p iU l
    (q ≫ (G.innerIso s).hom) iV l' π' (s * w) c z hW₁ hl hU K hK hK'₁ φ hφ.1
  -- the simple roots of the standard target as a finite set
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
  have hq₁' : SubgroupFunctor.range (q ≫ (G.innerIso s).hom) =
      standardParabolic r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf) := by
    rw [hQf]
    exact hq₁
  have hlq₁' : SubgroupFunctor.range (l' ≫ q ≫ (G.innerIso s).hom) =
      standardLevi r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf) := by
    rw [hQf]
    exact hlq₁
  -- a maximal compact with Iwasawa coverage for the minimal standard parabolic
  have hstr := Standard.parabolicStructure r.data.i r.data.ν hG hi hν ∅ (Set.empty_subset _)
  have : IsClosedImmersion (Standard.parabolicHom r.data.i r.data.ν ∅).hom.hom.left :=
    hstr.1.isClosedSubgroup
  have : IsAffine (Standard.parabolicScheme r.data.i r.data.ν ∅).X.left :=
    isAffine_of_isAffineHom (Standard.parabolicHom r.data.i r.data.ν ∅).hom.hom.left
  obtain ⟨L, hmaxL, hL₀, hinf⟩ := exists_iwasawaCompact_infinite_eq hfin hG
    (Standard.parabolicHom r.data.i r.data.ν ∅) hstr.1
    (Standard.leviToParabolic r.data.i r.data.ν ∅) hstr.2.1 hmax
  have hrange₀ : SubgroupFunctor.range (Standard.parabolicHom r.data.i r.data.ν ∅) =
      standardParabolic r.data.i r.data.ν ∅ :=
    (Standard.isRepresentedBy_parabolicHom r.data.i r.data.ν ∅).2
  have hLp : IsIwasawaCompact p L := hL₀.of_range_le (by
    rw [hrange₀, r.isCompatible.parabolic_eq]
    exact ((hord.1 ∅ r.data.J (Set.empty_subset _) r.isCompatible.subset_simpleRoots).1).mp
      (Set.empty_subset _))
  have hLq : IsIwasawaCompact (q ≫ (G.innerIso s).hom) L := hL₀.of_range_le (by
    rw [hrange₀, hq₁]
    exact ((hord.1 ∅ J' (Set.empty_subset _) hJ').1).mp (Set.empty_subset _))
  have hQ₁ : IsParabolicSubgroup (q ≫ (G.innerIso s).hom) := hQ.comp_iso (G.innerIso s)
  -- the standard case for `L`, transported to `K`
  have hDC₁ : DifferenceConclusion r hA hT (q ≫ (G.innerIso s).hom) iU iV π' n.val
      (c ≫ (M.innerIso z).inv) hK hK'₁ φ :=
    DifferenceConclusion.of_compactChange r hA hT π' n.val (c ≫ (M.innerIso z).inv) hG hU hQ₁ hV
      hl' hmulQ hW₂ hK hLp hK'₁ hLq hmax hmaxL hinf rho hsmooth hcalc hrho φ hφ
      (fun ψ hψ => exists_difference_of_standard hCT hExp r hA hT π' n (c ≫ (M.innerIso z).inv)
        hG hU hQ₁ hV hl' hmulQ hπ' hW₂ Qf hq₁' hlq₁' L hLp hLq hL₀ hmaxL rho hsmooth hcalc hrho
        ψ hψ)
  -- back to the representative `s w`
  have hDC₂ : DifferenceConclusion r hA hT (q ≫ (G.innerIso s).hom) iU iV π' (s * w) c hK hK'₁
      φ := by
    obtain ⟨t, f, k, root, hd, hsep, R, hR⟩ := hDC₁
    refine ⟨t, f, k, root, hd, hsep, R, fun lam hlam => ?_⟩
    have hopf : hK.intertwiningOperator hK'₁ iU l iV (c ≫ (M.innerIso z).inv) π' n.val φ lam =
        hK.intertwiningOperator hK'₁ iU l iV c π' (s * w) φ lam := funext (hop₂ lam)
    obtain ⟨h1, h2⟩ := hR lam hlam
    rw [hopf] at h1 h2
    rw [hparam] at h2
    exact ⟨h1, h2⟩
  exact DifferenceConclusion.of_conjugate_target r hA hT hV s hK hK' hK'₁
    (fun lam => eisensteinSeries_leftRationalInvariant hK hφ.1 hU hl lam) hop₁ hheight hDC₂

end Langlands.Global
