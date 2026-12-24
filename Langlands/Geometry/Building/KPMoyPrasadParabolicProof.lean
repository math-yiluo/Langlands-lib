import Langlands.Geometry.Building.KPMoyPrasadParabolic
import Langlands.Geometry.Building.KPMoyPrasadLeviProof
import Langlands.BruhatTits.SpecialCompact.LeviApartmentRestriction
import Langlands.GroupScheme.Rational.SemistandardSpectralDynamicCoverageProof
import Langlands.GroupScheme.Rational.ParabolicRootPresentationExistenceReduction
import Langlands.GroupScheme.Dynamic.OppositeParabolicUniquenessProof

/-! # Proof of parabolic factorization for translated weak and strict filtrations -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.SpecialCompact

namespace Langlands.Geometry.Building
namespace MoyPrasadParabolic

section Groups

variable {H : Type u} [Group H]

/-- Strict membership has one positive-depth witness, even for the cut at zero. -/
theorem mem_strict {K : NNReal → Subgroup H} (hK : Antitone K) {r : NNReal} {x : H} :
    x ∈ (⨆ s > r, K s) ↔ ∃ s > r, x ∈ K s := by
  let A := fun s : Set.Ioi r => K s.val
  have : Nonempty (Set.Ioi r) := ⟨⟨r + 1, lt_add_one r⟩⟩
  have hd : Directed (· ≤ ·) A := fun a b =>
    ⟨⟨min a.val b.val, lt_min (show r < a.val from a.property)
      (show r < b.val from b.property)⟩, hK (min_le_left _ _), hK (min_le_right _ _)⟩
  have he : iSup A = ⨆ s > r, K s := iSup_subtype
  rw [← he, Subgroup.mem_iSup_of_directed hd]
  exact ⟨fun ⟨s, hs⟩ => ⟨s.val, s.property, hs⟩, fun ⟨s, hr, hs⟩ => ⟨⟨s, hr⟩, hs⟩⟩

theorem inf_strict {K L : NNReal → Subgroup H} (hK : Antitone K) {M : Subgroup H}
    (h : ∀ s, 0 < s → K s ⊓ M = L s) (r : NNReal) :
    (⨆ s > r, K s) ⊓ M = ⨆ s > r, L s := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs, hx'⟩ := (mem_strict hK).mp hx.1
    have hsL : L s ≤ ⨆ t > r, L t := le_iSup_of_le s (le_iSup_of_le hs le_rfl)
    apply hsL
    rw [← h s (lt_of_le_of_lt zero_le hs)]
    exact ⟨hx', hx.2⟩
  · refine iSup₂_le fun s hs => ?_
    rw [← h s (lt_of_le_of_lt zero_le hs)]
    exact inf_le_inf_right M (le_iSup_of_le s (le_iSup_of_le hs le_rfl))

/-- Each element of the union has a decomposition already at a single deeper
level. Uniqueness in the ambient cell applies to the entire union. -/
theorem strict_bijective {K : NNReal → Subgroup H} (hK : Antitone K)
    {M N V : Subgroup H}
    (hcell : Function.Injective (fun t : V × M × N => (t.1 : H) * t.2.1 * t.2.2))
    (h : ∀ s, 0 < s → HasIwahoriIntersectionDecomposition (K s) M N V) (r : NNReal) :
    HasIwahoriIntersectionDecomposition (⨆ s > r, K s) M N V := by
  let A := ⨆ s > r, K s
  refine hasIwahoriIntersectionDecomposition_of_surjective A M N V (A ⊓ N) (A ⊓ V)
    inf_le_left inf_le_left inf_le_right inf_le_right hcell ?_
  intro x
  obtain ⟨s, hs, hx⟩ := (mem_strict hK).mp x.property
  have hsA : K s ≤ A := le_iSup_of_le s (le_iSup_of_le hs le_rfl)
  obtain ⟨t, ht⟩ := (h s (lt_of_le_of_lt zero_le hs)).2 ⟨x.val, hx⟩
  refine ⟨(⟨t.1, hsA t.1.property.1, t.1.property.2⟩,
    ⟨t.2.1, hsA t.2.1.property.1, t.2.1.property.2⟩,
    ⟨t.2.2, hsA t.2.2.property.1, t.2.2.property.2⟩), ?_⟩
  have he := congrArg (fun y : K s => (y : H)) ht
  exact Subtype.ext he

variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- Inversion reverses the three factors. -/
theorem reverse_product {K M N V : Subgroup H}
    (h : IsHomeomorph (orderedIntersectionProduct K M N V)) :
    IsHomeomorph (orderedIntersectionProduct K M V N) := by
  let d : (↥(K ⊓ N) × ↥(K ⊓ M) × ↥(K ⊓ V)) ≃ₜ
      (↥(K ⊓ V) × ↥(K ⊓ M) × ↥(K ⊓ N)) :=
    { toFun := fun t => (t.2.2⁻¹, t.2.1⁻¹, t.1⁻¹)
      invFun := fun t => (t.2.2⁻¹, t.2.1⁻¹, t.1⁻¹)
      left_inv := by intro t; simp
      right_inv := by intro t; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : orderedIntersectionProduct K M V N =
      (Homeomorph.inv K) ∘ orderedIntersectionProduct K M N V ∘ d := by
    funext t
    apply Subtype.ext
    change (t.1 : H) * t.2.1 * t.2.2 =
      ((t.2.2 : H)⁻¹ * (t.2.1 : H)⁻¹ * (t.1 : H)⁻¹)⁻¹
    simp [mul_assoc]
  rw [he]
  exact (Homeomorph.inv K).isHomeomorph.comp (h.comp d.isHomeomorph)

/-- Transport an ordered product by a single inner automorphism on the group
and its restrictions to each of the three intersections. -/
theorem conj_product {K M N V : Subgroup H} (g : H)
    (h : IsHomeomorph (orderedIntersectionProduct K M N V)) :
    let c := (MulAut.conj g).toMonoidHom
    IsHomeomorph (orderedIntersectionProduct (K.map c) (M.map c) (N.map c) (V.map c)) := by
  let c := (MulAut.conj g).toMonoidHom
  have hi : Function.Injective c := (MulAut.conj g).injective
  let e : H ≃ₜ H :=
    { (MulAut.conj g).toEquiv with
      continuous_toFun := by change Continuous (fun x => g * x * g⁻¹); fun_prop
      continuous_invFun := by change Continuous (fun x => g⁻¹ * x * g); fun_prop }
  let eK : K ≃ₜ K.map c := e.subtype (fun _ => (Subgroup.mem_map_iff_mem hi).symm)
  let f (L : Subgroup H) : ↥(K ⊓ L) ≃ₜ ↥(K.map c ⊓ L.map c) :=
    e.subtype (fun _ => and_congr (Subgroup.mem_map_iff_mem hi).symm
      (Subgroup.mem_map_iff_mem hi).symm)
  let d := (f V).prodCongr ((f M).prodCongr (f N))
  have he : orderedIntersectionProduct (K.map c) (M.map c) (N.map c) (V.map c) =
      eK ∘ orderedIntersectionProduct K M N V ∘ d.symm := by
    funext t
    obtain ⟨a, rfl⟩ := d.surjective t
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    apply Subtype.ext
    change c a.1 * c a.2.1 * c a.2.2 = c ((a.1 : H) * a.2.1 * a.2.2)
    rw [map_mul, map_mul]
  exact (congrArg IsHomeomorph he).mpr (eK.isHomeomorph.comp (h.comp d.symm.isHomeomorph))

end Groups

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- A single product homeomorphism and the three intersection identities give
the two orders and the factor identities in every translated chart. -/
theorem translated_factors (hG : IsConnectedReductive G)
    {K M N V L U W : Subgroup (rationalPoints G)} (g : rationalPoints G)
    (h : IsTopologicalIwahoriDecomposition K M N V)
    (hL : K ⊓ M = L) (hU : K ⊓ N = U) (hW : K ⊓ V = W) :
    let c := (MulAut.conj g).toMonoidHom
    HasParabolicFactors (K.map c) (M.map c) (N.map c) (V.map c)
      (L.map c) (U.map c) (W.map c) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have : Smooth G.X.hom := hG.smooth
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have hf : IsHomeomorph (orderedIntersectionProduct K M N V) := h
  have hi : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  refine ⟨conj_product g hf, conj_product g (reverse_product hf), ?_, ?_, ?_⟩
  · rw [← Subgroup.map_inf _ _ _ hi, hL]
  · rw [← Subgroup.map_inf _ _ _ hi, hU]
  · rw [← Subgroup.map_inf _ _ _ hi, hW]

open MoyPrasadLeviProof

/-- In standard position, first use the positive-depth cover, then carry it
to strict depth before applying the open-cell homeomorphism. -/
theorem standard_factors (P : ParahoricBuildingData G) (Zf : P.CentralizerFiltration)
    (hP : P.SatisfiesApartmentAxioms) (hZ : Zf.SatisfiesFiltrationAxioms)
    (x : P.Apartment) (ν : cocharacterLattice P.S) (hν : IsGenericCocharacter P.i ν)
    (J : Set (characterLattice P.S)) (hJ : J ⊆ simpleRelativeRoots P.i ν) :
    haveI : IsAffineHom (Standard.leviScheme P.i ν J).X.hom :=
      (Standard.isClosedSubgroup_leviHom P.i ν J).isAffineHom
    haveI : Mono (Standard.leviTorusHom P.i ν J).hom.hom.left :=
      (Standard.isMaximalSplitTorus_leviTorusHom P.i ν J
        P.isMaximalSplitTorus).isSplitSubtorus.mono
    ∀ (DM : KPApartmentData (Standard.leviTorusHom P.i ν J) (localFieldOrder F))
      (xM : DM.Apartment), IsLeviRestriction (Standard.leviHom P.i ν J) x xM →
      ∀ g : rationalPoints G,
        HasParabolicDepthFactors g
          (fun r => (Zf.moyPrasad x r).map (MulAut.conj g).toMonoidHom)
          (fun r => (Zf.moyPrasadPlus x r).map (MulAut.conj g).toMonoidHom)
          (standardLeviPoints P.i ν J) (standardUnipotentPoints P.i ν J)
          (standardOppositeUnipotentPoints P.i ν J)
          (fun r => (Zf.leviMoyPrasad (Standard.leviHom P.i ν J) xM r).map
            (rationalPoints.map (Standard.leviHom P.i ν J)))
          (fun r => standardRadicalDepth P.toValuationBuildingData x ν J r)
          (fun r => standardRadicalDepth P.toValuationBuildingData x (-ν) (Neg.neg '' J) r) := by
  let : IsAffineHom (Standard.leviScheme P.i ν J).X.hom :=
    (Standard.isClosedSubgroup_leviHom P.i ν J).isAffineHom
  let : Mono (Standard.leviTorusHom P.i ν J).hom.hom.left :=
    (Standard.isMaximalSplitTorus_leviTorusHom P.i ν J P.isMaximalSplitTorus).isSplitSubtorus.mono
  intro DM xM hx g
  have hG := P.isConnectedReductive
  have hi := P.isMaximalSplitTorus
  obtain ⟨ζ, hζ⟩ := (standardCocharacter F G hG P.S P.i hi ν hν J hJ).1
  have hweak := fun (s : NNReal) (hs : 0 < s) =>
    moyPrasad_intersections_and_iwahori_of_surjective P Zf x ν J s hζ
      (moyPrasadRadicalDepthProduct_surjective P Zf hP hZ.1 x s hs ν hν J hζ)
  have hlevi := fun (s : NNReal) (hs : 0 < s) =>
    (moyPrasadLeviIntersection F G P Zf hP hZ x s hs ν hν J hJ DM xM hx).symm
  have htop := isTopologicalIwahoriDecomposition_of_bijective hG P.i hi ν hν J hJ
  constructor
  · intro s hs
    obtain ⟨hpos, hneg, hbij⟩ := hweak s hs
    exact translated_factors hG g (htop _ hbij) (hlevi s hs) hpos hneg
  · intro r
    have ha := Zf.moyPrasad_antitone x
    have hcell := standardTripleProduct_injective P.i ν
      (relativeRootNegation F G hG P.S P.i hi) hζ
    have hbij := strict_bijective ha hcell (fun s hs => (hweak s hs).2.2) r
    exact translated_factors hG g (htop _ hbij) (inf_strict ha hlevi r)
      (inf_strict ha (fun s hs => (hweak s hs).1) r)
      (inf_strict ha (fun s hs => (hweak s hs).2.1) r)

end MoyPrasadParabolic

/-- Parabolic factorization for the two families of translates associated
with a supplied centralizer filtration. -/
theorem moyPrasadParabolicDecomposition : MoyPrasadParabolicDecompositionStatement.{u} := by
  intro F _ _ _ _ G _ P Zf hP hZ p q hlevi hinter
  have hG := P.isConnectedReductive
  have hi := P.isMaximalSplitTorus
  obtain ⟨ζ, rfl⟩ := semistandardSpectralDynamicCoverage F G hG P.S P.i hi p
  obtain ⟨ξ, rfl⟩ := semistandardSpectralDynamicCoverage F G hG P.S P.i hi q
  obtain ⟨hq, hv⟩ := oppositeDynamicParabolicUniqueness F G hG
    (CommGroupScheme.groupHom ζ ≫ P.i) (CommGroupScheme.groupHom ξ ≫ P.i) hlevi hinter
  obtain ⟨ν, hν, -, hζ, hPar, hLevi⟩ :=
    exists_generic_standardFace_realizing relativeRootNegation hG P.i hi ζ
  let J := simpleRootFace P.i ν ζ
  have hJ : J ⊆ simpleRelativeRoots P.i ν := hζ.1
  have hUni := ((standardCocharacter F G hG P.S P.i hi ν hν J hJ).2 ζ hζ).2.2
  have hneg := relativeRootNegation F G hG P.S P.i hi
  obtain ⟨hParNeg, -, hUniNeg⟩ := standard_eq_dynamic_of_relativeRootNegation
    relativeRootNegation F G hG P.S P.i hi (-ν) (hν.neg P.i ν)
      (Neg.neg '' J) (-ζ) (hζ.neg P.i ν hneg)
  rw [groupHom_neg_comp_eq_oppositeCocharacter] at hParNeg hUniNeg
  refine ⟨ν, J, hν, hJ, hPar.symm, hq.trans hParNeg.symm, hLevi.symm,
    hUni.symm, hv.trans hUniNeg.symm, ?_⟩
  intro x
  let : IsAffineHom (Standard.leviScheme P.i ν J).X.hom :=
    (Standard.isClosedSubgroup_leviHom P.i ν J).isAffineHom
  let : Mono (Standard.leviTorusHom P.i ν J).hom.hom.left :=
    (Standard.isMaximalSplitTorus_leviTorusHom P.i ν J hi).isSplitSubtorus.mono
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let : Smooth (Standard.leviScheme P.i ν J).X.hom :=
    (standardLevi_isConnectedReductive hG P.i hi ν hν J hJ).smooth
  have hj := Standard.isRepresentedBy_leviHom P.i ν J
  change standardLevi P.i ν J = _ at hLevi
  rw [hLevi] at hj
  have hx := isLeviRestriction_leviApartmentProjection hi.isSplitSubtorus.1 P.i
    (Standard.leviTorusHom P.i ν J) (Standard.leviHom P.i ν J)
    (Standard.leviTorusHom_comp P.i ν J) ζ hj (Standard.isClosedSubgroup_leviHom P.i ν J)
    hG hi P.apartment x
  refine ⟨_, _, hx, ?_⟩
  intro g
  have h := MoyPrasadParabolic.standard_factors P Zf hP hZ x ν hν J hJ _ _ hx g
  unfold standardLeviPoints standardOppositeUnipotentPoints standardUnipotentPoints at h
  rw [hLevi, hUni, hUniNeg, ← hv] at h
  exact h

end Langlands.Geometry.Building
