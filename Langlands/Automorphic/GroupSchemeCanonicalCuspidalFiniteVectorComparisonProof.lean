import Langlands.Automorphic.GroupSchemeCanonicalCuspidalFiniteVectorComparisonStatement
import Langlands.Automorphic.GroupSchemeCanonicalFullAEL2ContinuousCuspidalityProof
import Langlands.Global.AdelicIrreducibleSubrepresentationFiniteVectorAutomorphyProof
import Langlands.TraceFormula.IsotypicTrace.OccurrenceHilbertSum

/-! # Finite-vector comparison in the canonical cuspidal space -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open AdelicGroupPoints InfiniteAdelicGroupPoints

private theorem canonicalL2FiniteVector_of_representative
    {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (K : Subgroup (AdelicGroupPoints F G))
    (w : Lp ℂ 2 (canonicalMeasure F G)) (φ : AdelicGroupPoints F G → ℂ)
    (hφc : Continuous φ) (hφi : IsLeftInvariantUnder F G (canonicalRationalSubgroup F G) φ)
    (hφK : IsInfiniteSubgroupFiniteFunction F G (K.comap (ofInfinite F G).toMonoidHom) φ)
    (hlevel : ∃ L : Subgroup (FiniteAdelicGroupPoints F G),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
        ∀ l ∈ L, ∀ g, φ (g * ofFinite F G l) = φ g)
    (hEq : (w : CanonicalQuotient F G → ℂ) =ᵐ[canonicalMeasure F G] fun q => φ q.out) :
    IsCanonicalL2FiniteVector hG K w := by
  let Γ := canonicalRationalSubgroup F G
  let Q := CanonicalQuotient F G
  let dq := canonicalMeasure F G
  let hInv := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
  let R := canonicalL2RightAction F G centralSplitTorusCharacter hG
  let f : C(Q, ℂ) :=
    ⟨LeftCosetSpace.lift Γ φ (fun r => hφi r r.property), hφc.quotient_lift _⟩
  have hf (q : Q) : f q = φ q.out := by
    calc
      f q = f (LeftCosetSpace.mk Γ q.out) := congrArg f (Quotient.out_eq q).symm
      _ = φ q.out := rfl
  have hfae : (w : Q → ℂ) =ᵐ[dq] f := hEq.trans (ae_of_all _ fun q => (hf q).symm)
  let C := quotientContinuousL2Submodule F G (S := canonicalRestrictionTorus F G)
    (j := canonicalRestrictionComponent F G) dq
  let v : C := ⟨f, (Lp.memLp w).ae_eq hfae⟩
  let j : C →ₗ[ℂ] Lp ℂ 2 dq := quotientContinuousL2ToLp F G dq
  let ρ := quotientContinuousL2RightAction F G dq hInv
  have hjv : j v = w :=
    Lp.ext ((coeFn_quotientContinuousL2ToLp F G dq v).trans hfae.symm)
  have hj (g : AdelicGroupPoints F G) : j (ρ g v) = R g w := calc
    _ = R g (j v) := quotientContinuousL2ToLp_rightAction F G dq hInv g v
    _ = _ := congrArg (R g) hjv
  let ev : C →ₗ[ℂ] (AdelicGroupPoints F G → ℂ) :=
    { toFun := fun a x => a.val (LeftCosetSpace.mk Γ x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Injective ev := by
    intro a b hab
    apply Subtype.ext
    apply ContinuousMap.ext
    intro q
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
    exact congrFun hab x
  have hevt (g x : AdelicGroupPoints F G) : ev (ρ g v) x = φ (x * g) := by
    change f (LeftCosetSpace.rightTranslate Γ g (LeftCosetSpace.mk Γ x)) = _
    rw [LeftCosetSpace.rightTranslate_mk]
    rfl
  constructor
  · let Kinf := K.comap (ofInfinite F G).toMonoidHom
    let U : Submodule ℂ C :=
      Submodule.span ℂ (Set.range fun k : Kinf => ρ (ofInfinite F G k.val) v)
    have he : U.map ev = Submodule.span ℂ
        (Set.range fun k : Kinf => fun x => φ (x * ofInfinite F G k.val)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      apply congrArg (Submodule.span ℂ)
      apply congrArg Set.range
      funext k x
      exact hevt _ _
    let : FiniteDimensional ℂ (U.map ev) := he.symm ▸ hφK
    let : Module.Finite ℂ ↥U :=
      Module.Finite.equiv (Submodule.equivMapOfInjective ev hev U).symm
    have hm : U.map j = Submodule.span ℂ (Set.range fun k : Kinf => R (ofInfinite F G k.val) w) := by
      rw [Submodule.map_span, ← Set.range_comp]
      apply congrArg (Submodule.span ℂ)
      apply congrArg Set.range
      funext k
      exact hj _
    change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Kinf => R (ofInfinite F G k.val) w))
    rw [← hm]
    exact Module.Finite.map U j
  · obtain ⟨L, hLo, hL⟩ := hlevel
    refine ⟨L, hLo, fun l hl => ?_⟩
    have hfix : ρ (ofFinite F G l) v = v := by
      apply hev
      funext x
      exact (hevt _ _).trans (hL l hl x)
    change R (ofFinite F G l) w = w
    rw [← hj, hfix, hjv]

/-- Compare the square-integrable classical cuspidal image with the finite vectors
on each finite orthogonal sum of irreducible cuspidal subrepresentations. -/
theorem groupSchemeCanonicalCuspidalFiniteVectorComparison :
    GroupSchemeCanonicalCuspidalFiniteVectorComparisonStatement.{u} := by
  classical
  intro F _ _ G _ _ _ hPD hG K hK N d rho hN hrho hsmooth hcalc Index _ V hV hVS hOrtho w hw
  let S := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
  let R := canonicalL2RightAction F G centralSplitTorusCharacter hG
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let C := (canonicalCuspidalFormL2Image F G centralSplitTorusCharacter Kinf rho hsmooth hcalc
    hPD hG hrho hK.isMaximalCompact_comap_ofInfinite hN).toSubmodule
  have hle : (⨆ i, V i) ≤ S := iSup_le hVS
  have hRep (x : Lp ℂ 2 (canonicalMeasure F G)) (hx : x ∈ S) :=
    mem_canonicalCuspidalFormL2Image_iff_representative F G hPD hG Kinf rho hN hrho
      hK.isMaximalCompact_comap_ofInfinite hsmooth hcalc x hx
  constructor
  · intro hwC
    obtain ⟨φ, hφ, hcent, hEq⟩ := (hRep w (hle hw)).mp hwC
    exact canonicalL2FiniteVector_of_representative hG K w φ hφ.2.1.1
      (LeftCosetSpace.invariant_sup (canonicalSubgroup F G) φ hcent hφ.1)
      hφ.2.2.1 hφ.2.1.2.2 hEq
  · intro hfin
    let (i : Index) : CompleteSpace (V i) := (hV i).1.completeSpace_coe
    let π := canonicalL2BoundedRightAction hG
    have hUnitary (g : AdelicGroupPoints F G) (v z : Lp ℂ 2 (canonicalMeasure F G)) :
        inner ℂ (π g v) (π g z) = inner ℂ v z :=
      (show _ →ₗᵢ[ℂ] _ from ⟨(π g).toLinearMap, norm_canonicalL2RightAction hG g⟩).inner_map_map v z
    have hcomm (i : Index) (g : AdelicGroupPoints F G) :
        (V i).starProjection (R g w) = R g ((V i).starProjection w) :=
      Langlands.TraceFormula.IsotypicTrace.starProjection_commute π hUnitary (V i) g
        ((hV i).2.2.1 g) ((hV i).2.2.1 g⁻¹) w
    have hProjFinite (i : Index) : IsCanonicalL2FiniteVector hG K ((V i).starProjection w) := by
      let U := Submodule.span ℂ (Set.range fun k : Kinf => R (ofInfinite F G k.val) w)
      let : FiniteDimensional ℂ U := hfin.1
      constructor
      · have hm : U.map (V i).starProjection.toLinearMap =
            Submodule.span ℂ (Set.range fun k : Kinf => R (ofInfinite F G k.val) ((V i).starProjection w)) := by
          rw [Submodule.map_span, ← Set.range_comp]
          apply congrArg (Submodule.span ℂ)
          apply congrArg Set.range
          funext k
          exact hcomm i _
        change FiniteDimensional ℂ
          (Submodule.span ℂ (Set.range fun k : Kinf => R (ofInfinite F G k.val) ((V i).starProjection w)))
        rw [← hm]
        exact Module.Finite.map U (V i).starProjection.toLinearMap
      · obtain ⟨L, hLo, hL⟩ := hfin.2
        exact ⟨L, hLo, fun l hl => (hcomm i _).symm.trans
          (congrArg (V i).starProjection (hL l hl))⟩
    have hProjClassical (i : Index) : (V i).starProjection w ∈ C := by
      have hx := (V i).starProjection_apply_mem w
      obtain ⟨φ, hφ, hcent, hEq⟩ := irreducibleSubrepresentationFiniteVectorAutomorphy F G hG K
        rho hsmooth hcalc hK hrho (V i) (hV i) _ hx (hProjFinite i)
      exact (hRep _ (hVS i hx)).mpr ⟨φ, hφ, hcent, hEq⟩
    change w ∈ C
    rw [← hOrtho.sum_projection_of_mem_iSup w hw]
    exact Submodule.sum_mem C fun i _ => hProjClassical i

end Langlands.Global.RestrictionSplitCentre
