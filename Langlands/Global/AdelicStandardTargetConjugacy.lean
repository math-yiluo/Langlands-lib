import Langlands.Global.AdelicEisensteinUnitaryExponentStatement
import Langlands.Global.AdelicIntertwiningStandardizationProof
import Langlands.GroupScheme.Rational.ParabolicRootPresentationAmbientTransport
import Langlands.GroupScheme.Rational.MinimalParabolicConjugacyProof
import Langlands.GroupScheme.Rational.MinimalParabolicSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.RootSignParabolicLie
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Dynamic.PresentationComparison

/-! # Rational conjugacy of standard targets with their positive split chambers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam target : StandardParabolicFamily F G)

local notation "RationalPoint" => (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

omit [NumberField F] in
private theorem cocharacter_conjugation
    (g : RationalPoint) (e : target.T ≅ fam.T)
    (h : target.i ≫ (G.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ fam.i)
    (ζ : cocharacterLattice target.T) :
    (CommGroupScheme.groupHom ζ ≫ target.i) ≫ (G.innerIso g).hom =
      CommGroupScheme.groupHom (cocharacterLattice.congr e ζ) ≫ fam.i := by
  rw [Category.assoc, h, ← Category.assoc, cocharacterLattice.congr_apply]
  rfl

private theorem chamberConjugacy :
    ∃ (g : RationalPoint) (e : target.T ≅ fam.T),
      target.i ≫ (G.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ fam.i ∧
      ∀ α : characterLattice target.T,
        characterLattice.congr e α ∈ simpleRelativeRoots fam.i fam.ν ↔
          α ∈ simpleRelativeRoots target.i target.ν := by
  obtain ⟨B, p, hp, hpRange, _⟩ :=
    (fam.rootPresentation ⟨∅, Set.empty_subset _⟩).exists_minimalParabolic
  obtain ⟨D, q, hq, hqRange, _⟩ :=
    (target.rootPresentation ⟨∅, Set.empty_subset _⟩).exists_minimalParabolic
  change SubgroupFunctor.range p =
    Dynamic.parabolic (CommGroupScheme.groupHom fam.ν ≫ fam.i) at hpRange
  change SubgroupFunctor.range q =
    Dynamic.parabolic (CommGroupScheme.groupHom target.ν ≫ target.i) at hqRange
  let : Mono p.hom.hom.left := hp.1.isClosedSubgroup.mono
  let : Mono q.hom.hom.left := hq.1.isClosedSubgroup.mono
  let : Mono p.hom.hom := Over.mono_of_mono_left _
  let : Mono q.hom.hom := Over.mono_of_mono_left _
  let : Mono fam.i.hom.hom := Over.mono_of_mono_left _
  let : Mono target.i.hom.hom := Over.mono_of_mono_left _
  have hpT : SubgroupFunctor.range fam.i ≤ SubgroupFunctor.range p := by
    rw [hpRange]
    exact (range_le_centralizer_groupHom_comp fam.i fam.ν).trans (Dynamic.centralizer_le_parabolic _)
  have hqT : SubgroupFunctor.range target.i ≤ SubgroupFunctor.range q := by
    rw [hqRange]
    exact (range_le_centralizer_groupHom_comp target.i target.ν).trans (Dynamic.centralizer_le_parabolic _)
  obtain ⟨lp, hlp⟩ := SubgroupFunctor.exists_factor_of_range_le hpT
  obtain ⟨lq, hlq⟩ := SubgroupFunctor.exists_factor_of_range_le hqT
  obtain ⟨g₀, e₀, he₀⟩ := minimalParabolicConjugacy F G fam.connectedReductive D B q p hq hp
  have hqLift : (lq ≫ e₀.hom) ≫ p = target.i ≫ (G.innerIso g₀).hom := by
    rw [Category.assoc, ← he₀, ← Category.assoc, hlq]
  obtain ⟨x, eT, hT⟩ := minimalParabolicSplitTorusConjugacy F G fam.connectedReductive B p hp
    target.T fam.T (target.i ≫ (G.innerIso g₀).hom) fam.i
    (target.maximalSplit.comp_iso (G.innerIso g₀)) fam.maximalSplit (lq ≫ e₀.hom) lp hqLift hlp
  let e : target.T ≅ fam.T :=
    { hom := Additive.ofMul eT.hom
      inv := Additive.ofMul eT.inv
      hom_inv_id := congrArg Additive.ofMul eT.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul eT.inv_hom_id }
  let y := x ≫ p.hom.hom
  let g := y * g₀
  let E := G.innerIso g
  let eB := e₀ ≪≫ B.innerIso x
  have heB : q ≫ E.hom = eB.hom ≫ p := by
    simp only [E, g, innerIso_mul_hom, ← Category.assoc, he₀, eB, Iso.trans_hom]
    rw [Category.assoc, ← innerIso_hom_comp p x, Category.assoc]
  have hi : target.i ≫ E.hom = CommGroupScheme.groupHom e.hom ≫ fam.i := by
    rw [← hlq, Category.assoc, heB]
    change lq ≫ (e₀.hom ≫ (B.innerIso x).hom) ≫ p = eT.hom ≫ fam.i
    rw [← Category.assoc, ← Category.assoc, hT, Category.assoc, hlp]
  have hRange := (Dynamic.range_eq_parabolic_comp_iso_iff q _ E).mpr hqRange
  rw [heB, SubgroupFunctor.range_iso_comp, hpRange, cocharacter_conjugation fam target g e hi] at hRange
  have hgen : IsGenericCocharacter fam.i (cocharacterLattice.congr e target.ν) :=
    (isGenericCocharacter_of_transport_iff e E hi target.ν).mpr target.generic
  have hPositive : positiveRelativeRoots fam.i (cocharacterLattice.congr e target.ν) =
      positiveRelativeRoots fam.i fam.ν := by
    ext α
    change (α ∈ relativeRoots fam.i ∧ 0 < _) ↔ (α ∈ relativeRoots fam.i ∧ 0 < _)
    apply and_congr_right
    intro hα
    have h₁ := RelativeRoot.nonnegative_rootSupport_of_parabolic_le
      fam.maximalSplit.isSplitSubtorus.1 fam.i (cocharacterLattice.congr e target.ν) fam.ν hRange.ge α hα
    have h₂ := RelativeRoot.nonnegative_rootSupport_of_parabolic_le
      fam.maximalSplit.isSplitSubtorus.1 fam.i fam.ν (cocharacterLattice.congr e target.ν) hRange.le α hα
    exact ⟨fun h => lt_of_le_of_ne (h₁ h.le) (fam.generic α hα).symm,
      fun h => lt_of_le_of_ne (h₂ h.le) (hgen α hα).symm⟩
  have hSimple : simpleRelativeRoots fam.i (cocharacterLattice.congr e target.ν) =
      simpleRelativeRoots fam.i fam.ν := by
    simp only [simpleRelativeRoots, hPositive]
  refine ⟨g, e, hi, fun α => ?_⟩
  rw [← hSimple]
  exact simpleRelativeRoots_mem_of_transport_iff e E hi target.ν α

/-- Any standard target from a second family is rationally conjugate to a target
in the first. The parabolic isomorphism, split-component map, radical image and
dominant positive points are compatible with the same conjugation. -/
def StandardTargetConjugacyStatement : Prop :=
  ∀ Q : StandardIndex F G target.i target.ν,
    ∃ (J : StandardIndex F G fam.i fam.ν) (g : RationalPoint)
      (j : target.P Q ≅ fam.P J) (a : target.A Q ⟶ fam.A J),
      target.p Q ≫ (G.innerIso g).hom = j.hom ≫ fam.p J ∧
      CommGroupScheme.groupHom a ≫ fam.a J ≫ fam.l J = target.a Q ≫ target.l Q ≫ j.hom ∧
      SubgroupFunctor.range (target.iU Q ≫ target.p Q) =
        (SubgroupFunctor.range (fam.iU J ≫ fam.p J)).comap (G.innerIso g).hom ∧
      ∀ s : PositiveRealTorus.intrinsicSubgroup F (target.A Q), target.IsDominantSplitPoint Q s →
        ∃ t : PositiveRealTorus.intrinsicSubgroup F (fam.A J), fam.IsDominantSplitPoint J t ∧
          map F (target.P Q) (fam.P J) j.hom
            (PositiveRealTorus.positivePointMap F (target.P Q) (target.A Q) (target.a Q ≫ target.l Q) s) =
            PositiveRealTorus.positivePointMap F (fam.P J) (fam.A J) (fam.a J ≫ fam.l J) t

set_option maxHeartbeats 4000000 in
theorem standardTargetConjugacy : fam.StandardTargetConjugacyStatement target := by
  intro Q
  obtain ⟨g, e, hTor, hSimple⟩ := chamberConjugacy fam target
  let E := G.innerIso g
  let roots := characterLattice.congr e '' Q.val
  have hRoots : roots ⊆ simpleRelativeRoots fam.i fam.ν := by
    rintro _ ⟨α, hα, rfl⟩
    exact (hSimple α).mpr (Q.property hα)
  let J : StandardIndex F G fam.i fam.ν := ⟨roots, hRoots⟩
  let r := (target.rootPresentation Q).compAmbientIso E
  obtain ⟨ζ, hζ', hP, hM⟩ := r.isCompatible.realization
  change cocharacterLattice target.T at ζ
  have hζ : IsStandardCocharacter target.i target.ν Q.val ζ :=
    (isStandardCocharacter_comp_ambientIso_iff target.i target.ν Q.val ζ E).mp hζ'
  let eta := cocharacterLattice.congr e ζ
  have hEta : IsStandardCocharacter fam.i fam.ν J.val eta := by
    refine ⟨J.property, ?_, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      exact (latticePairing_congr e α ζ).trans (hζ.2.1 α hα)
    · intro β hβ hJ
      obtain ⟨α, rfl⟩ := (characterLattice.congr e).surjective β
      change 0 < latticePairing fam.T (characterLattice.congr e α) (cocharacterLattice.congr e ζ)
      rw [latticePairing_congr]
      exact hζ.2.2 α ((hSimple α).mp hβ) (fun h => hJ ⟨α, h, rfl⟩)
  have hζE := cocharacter_conjugation fam target g e hTor ζ
  change SubgroupFunctor.range (target.p Q ≫ E.hom) =
    Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ (target.i ≫ E.hom)) at hP
  change SubgroupFunctor.range (target.l Q ≫ target.p Q ≫ E.hom) =
    Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ (target.i ≫ E.hom)) at hM
  obtain ⟨hPJ, hMJ, -⟩ := (standardCocharacter F G fam.connectedReductive fam.T fam.i fam.maximalSplit
    fam.ν fam.generic J.val J.property).2 eta hEta
  have hPrange : SubgroupFunctor.range (target.p Q ≫ E.hom) = SubgroupFunctor.range (fam.p J) := by
    rw [hP, ← Category.assoc, hζE, (fam.isCompatible J).parabolic_eq, hPJ]
  have hMrange : SubgroupFunctor.range (target.l Q ≫ target.p Q ≫ E.hom) =
      SubgroupFunctor.range (fam.l J ≫ fam.p J) := by
    rw [hM, ← Category.assoc, hζE, (fam.isCompatible J).levi_eq, hMJ]
  have hPc := (fam.isCompatible J).parabolic.isClosedSubgroup
  have hQc := r.isCompatible.parabolic.isClosedSubgroup
  have hMc := (fam.isCompatible J).levi.isClosedSubgroup.comp hPc
  have hNc := r.isCompatible.levi.isClosedSubgroup.comp hQc
  let j := hQc.sourceIsoOfRangeEq hPc hPrange
  let k := hNc.sourceIsoOfRangeEq hMc hMrange
  have hj : j.hom ≫ fam.p J = target.p Q ≫ E.hom := hQc.sourceIsoOfRangeEq_hom_comp hPc hPrange
  have hk : k.hom ≫ fam.l J ≫ fam.p J = target.l Q ≫ target.p Q ≫ E.hom :=
    hNc.sourceIsoOfRangeEq_hom_comp hMc hMrange
  let : Mono (fam.p J).hom.hom.left := hPc.mono
  let : Mono (fam.p J).hom.hom := Over.mono_of_mono_left _
  let : Mono (fam.p J) := (Grp.forget _).mono_of_mono_map (f := fam.p J) ‹Mono (fam.p J).hom.hom›
  have hLevi : k.hom ≫ fam.l J = target.l Q ≫ j.hom := by
    apply (cancel_mono (fam.p J)).mp
    rw [Category.assoc, hk, Category.assoc, hj]
  obtain ⟨aG, haG⟩ := (fam.isCompatible J).splitComponent.exists_factor
    (target.isCompatible Q).splitComponent.isCentralSplitTorus.1.1
    ((target.isCompatible Q).splitComponent.isCentralSplitTorus.2.comp_iso k)
  let a : target.A Q ⟶ fam.A J := Additive.ofMul aG
  have ha : CommGroupScheme.groupHom a ≫ fam.a J ≫ fam.l J = target.a Q ≫ target.l Q ≫ j.hom := by
    change aG ≫ fam.a J ≫ fam.l J = _
    rw [← Category.assoc, haG, Category.assoc, hLevi]
  have hU : SubgroupFunctor.range (target.iU Q ≫ target.p Q) =
      (SubgroupFunctor.range (fam.iU J ≫ fam.p J)).comap E.hom := by
    apply (SubgroupFunctor.eq_comap_iso_iff E).mpr
    rw [← SubgroupFunctor.range_comp_iso, Category.assoc]
    exact (range_comp_unipotentRadical_eq_of_iso j hj (fam.isUnipotentRadical J).1
      (target.isUnipotentRadical Q).1).symm
  let : Mono fam.i.hom.hom := Over.mono_of_mono_left _
  let : Mono fam.i := (Grp.forget _).mono_of_mono_map (f := fam.i) ‹Mono fam.i.hom.hom›
  have hFactor : a ≫ fam.f J = target.f Q ≫ e.hom := by
    apply Additive.toMul.injective
    apply (cancel_mono fam.i).mp
    change (CommGroupScheme.groupHom a ≫ CommGroupScheme.groupHom (fam.f J)) ≫ fam.i =
      (CommGroupScheme.groupHom (target.f Q) ≫ CommGroupScheme.groupHom e.hom) ≫ fam.i
    have hf : CommGroupScheme.groupHom (target.f Q) ≫ target.i =
        target.a Q ≫ target.l Q ≫ target.p Q := (target.isCompatible Q).factor_comp
    calc
      _ = (CommGroupScheme.groupHom a ≫ fam.a J ≫ fam.l J) ≫ fam.p J := by
        rw [Category.assoc, (fam.isCompatible J).factor_comp]
        simp only [Category.assoc]
      _ = (target.a Q ≫ target.l Q ≫ target.p Q) ≫ E.hom := by
        rw [ha]
        simp only [Category.assoc, hj]
      _ = _ := by rw [← hf, Category.assoc, hTor, ← Category.assoc]
  refine ⟨J, g, j, a, hj.symm, ha, hU, fun s hs => ?_⟩
  let t : PositiveRealTorus.intrinsicSubgroup F (fam.A J) :=
    ⟨map F (target.A Q).toGrp (fam.A J).toGrp (CommGroupScheme.groupHom a) s.val,
      PositiveRealTorus.map_intrinsicSubgroup_le F (target.A Q) (fam.A J) a ⟨s.val, s.property, rfl⟩⟩
  refine ⟨t, ?_, ?_⟩
  · intro β hβ hJ
    obtain ⟨α, rfl⟩ := (characterLattice.congr e).surjective β
    have hChar : a ≫ (fam.f J ≫ characterLattice.congr e α) = target.f Q ≫ α := by
      rw [← Category.assoc, hFactor, characterLattice.congr_apply,
        Category.assoc, Iso.hom_inv_id_assoc]
    have hNorm := PositiveRealTorus.normCharacter_pullback F (target.A Q) (fam.A J)
      a (fam.f J ≫ characterLattice.congr e α) s.val
    rw [hChar] at hNorm
    exact hNorm ▸ hs α ((hSimple α).mp hβ) (fun h => hJ ⟨α, h, rfl⟩)
  · simp only [PositiveRealTorus.positivePointMap_apply]
    change map F (target.P Q) (fam.P J) j.hom
        (map F (target.A Q).toGrp (target.P Q) (target.a Q ≫ target.l Q) s.val) =
      map F (fam.A J).toGrp (fam.P J) (fam.a J ≫ fam.l J)
        (map F (target.A Q).toGrp (fam.A J).toGrp (CommGroupScheme.groupHom a) s.val)
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, ha, Category.assoc]

end Langlands.Global.StandardParabolicFamily
