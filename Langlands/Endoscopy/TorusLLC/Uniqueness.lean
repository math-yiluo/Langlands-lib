import Langlands.Endoscopy.TorusLLC.InducedFactors
import Langlands.Endoscopy.TorusLLC.FundamentalEquivalence
import Langlands.Endoscopy.TorusLLC.Reciprocity
import Langlands.GroupScheme.Torus.InducedTorusResolution
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.Rational.LocalFieldLinearTopologyProof
import Langlands.Topology.LocallyProfiniteProof
import Langlands.Topology.ComplexCharacterExtension
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Uniqueness via extension of continuous characters -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality MW
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj

section Extension

variable {A B : Type} [CommGroup A] [TopologicalSpace A] [NonarchimedeanGroup A]
  [CommGroup B] [TopologicalSpace B] [NonarchimedeanGroup B]

/-- Extend a continuous complex character along a topological group embedding by
first making the character trivial on the intersection with a small open subgroup. -/
theorem extend_nonarch_character (f : A →* B) (hf : _root_.Topology.IsEmbedding f)
    (χ : A →* ℂˣ) (hc : Continuous χ) : ∃ ψ : B →* ℂˣ, Continuous ψ ∧ ψ.comp f = χ := by
  obtain ⟨U, hu, he⟩ := hf.isInducing.isOpen_iff.mp
    (isOpen_ker_of_continuous_complex_character χ hc)
  have h1 : (1 : B) ∈ U := by
    rw [← map_one f]
    exact (show (1 : A) ∈ f ⁻¹' U by rw [he]; exact χ.ker.one_mem)
  obtain ⟨V, hv⟩ := NonarchimedeanGroup.is_nonarchimedean U (hu.mem_nhds h1)
  let q := QuotientGroup.mk' V.toSubgroup
  let m := q.comp f
  let g := m.rangeRestrict
  have hk : g.ker ≤ χ.ker := by
    intro a ha
    change a ∈ (χ.ker : Set A)
    rw [← he]
    apply hv
    apply (QuotientGroup.eq_one_iff (N := V.toSubgroup) (f a)).mp
    exact congrArg Subtype.val (show g a = 1 from ha)
  let θ := g.liftOfSurjective m.rangeRestrict_surjective ⟨χ, hk⟩
  obtain ⟨ψ, hψ⟩ := Langlands.Topology.exists_complex_character_extension m.range.subtype
    Subtype.val_injective θ
  refine ⟨ψ.comp q, ?_, ?_⟩
  · apply Langlands.Topology.continuous_monoidHom_of_open_subgroup V.toSubgroup V.isOpen
    have heq : (ψ.comp q).comp V.toSubgroup.subtype = 1 := by
      apply MonoidHom.ext
      intro v
      have hv : q v = 1 := (QuotientGroup.eq_one_iff _).mpr v.2
      exact (congrArg ψ hv).trans (map_one ψ)
    rw [heq]
    exact continuous_const
  · apply MonoidHom.ext
    intro x
    exact (DFunLike.congr_fun hψ (g x)).trans (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x)

end Extension

private theorem nonarch_of_td (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] : NonarchimedeanGroup G := by
  have ht := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2
  constructor
  intro U hu
  obtain ⟨V, -, hv⟩ := ht U hu
  exact ⟨V, hv⟩

section Nonarch

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Characters of a subtorus over a nonarchimedean local field extend continuously. -/
theorem extend_subtorus_character (T P : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (hP : IsTorus P.toGrp) (i : T.toGrp ⟶ P.toGrp)
    (hi : IsClosedSubgroup i) (χ : rationalPoints T.toGrp →* ℂˣ)
    (hc : PointContinuous hT.isConnectedReductive_of_fieldSplitting χ) :
    ∃ ψ : rationalPoints P.toGrp →* ℂˣ, PointContinuous hP.isConnectedReductive_of_fieldSplitting ψ ∧
      ψ.comp (rationalPoints.map i) = χ := by
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := hP.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := hT.isConnectedReductive_of_fieldSplitting.smooth
  let := hP.isConnectedReductive_of_fieldSplitting.smooth
  let := isAffine_of_isAffineHom T.toGrp.X.hom
  let := isAffine_of_isAffineHom P.toGrp.X.hom
  let := rationalPointTopology F T.toGrp.X
  let := rationalPointTopology F P.toGrp.X
  let : T2Space F := BruhatTits.localField_t2Space F
  let : IsClosedImmersion i.hom.hom.left := hi
  obtain ⟨_, _, _, _, -⟩ := localFieldLinearTopology F T.toGrp
  obtain ⟨_, _, _, _, -⟩ := localFieldLinearTopology F P.toGrp
  let := nonarch_of_td (rationalPoints T.toGrp)
  let := nonarch_of_td (rationalPoints P.toGrp)
  exact extend_nonarch_character (rationalPoints.map i)
    (isClosedEmbedding_rationalPointMap F i.hom.hom).isEmbedding χ hc

end Nonarch

variable {F : Type} [Field F] [TopologicalSpace F] [CharZero F]
  {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {ρ : W →ₜ* Gal(AlgebraicClosure F/F)} {r : Reciprocity ρ} {L M : Correspondence ρ}

/-- Normalized laws agree on induced tori, including finite products of restrictions. -/
theorem normalized_induced_eq (hr : IsWeilReciprocity ρ r) (hL : IsNormalizedTorusLLC ρ r L)
    (hM : IsNormalizedTorusLLC ρ r M) (P : CommGroupScheme (Spec (CommRingCat.of F)))
    (hP : IsInducedTorus P) (a : CentralParameters ρ hP.isTorus.isConnectedReductive_of_fieldSplitting) :
    (toTorusLaw ρ L hL.1).assign P hP.isTorus a = (toTorusLaw ρ M hM.1).assign P hP.isTorus a := by
  apply induced_character_ext hP
  intro E hE f x
  rw [← TorusLaw.natural _ _ _ (inducedTorus_isTorus E) _ f,
      ← TorusLaw.natural _ _ _ (inducedTorus_isTorus E) _ f]
  obtain ⟨y, rfl⟩ := (rationalPointsMulEquiv (inducedTorus E)).symm.surjective x
  obtain ⟨z, rfl⟩ := (inducedPointsEquiv E).symm.surjective y
  obtain ⟨w, rfl⟩ := (hr E).2.1 z
  rw [toTorusLaw_induced ρ L hL.1 r hL.2, toTorusLaw_induced ρ M hM.1 r hM.2]

/-- Restriction of continuous complex characters of rational points along a torus morphism. -/
def restrictRationalCharacter (T P : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (hP : IsTorus P.toGrp) (i : T.toGrp ⟶ P.toGrp) :
    {ψ : rationalPoints P.toGrp →* ℂˣ // PointContinuous hP.isConnectedReductive_of_fieldSplitting ψ} →
    {χ : rationalPoints T.toGrp →* ℂˣ // PointContinuous hT.isConnectedReductive_of_fieldSplitting χ} :=
  fun ψ => ⟨ψ.val.comp (rationalPoints.map i), by
    let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
    let := hP.isConnectedReductive_of_fieldSplitting.isAffineHom
    let := isAffine_of_isAffineHom T.toGrp.X.hom
    let := isAffine_of_isAffineHom P.toGrp.X.hom
    let := rationalPointTopology F T.toGrp.X
    let := rationalPointTopology F P.toGrp.X
    exact (show Continuous ψ.val from ψ.property).comp (continuous_rationalPointMap F i.hom.hom)⟩

omit [CharZero F] in
theorem restrictCharacter_surjective [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (T P : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (hP : IsTorus P.toGrp) (i : T.toGrp ⟶ P.toGrp)
    (hi : IsClosedSubgroup i) : Function.Surjective (restrictRationalCharacter T P hT hP i) := by
  intro χ
  obtain ⟨ψ, hc, he⟩ := extend_subtorus_character T P hT hP i hi χ.val χ.property
  exact ⟨⟨ψ, hc⟩, Subtype.ext he⟩

/-- If every torus maps to an induced torus with surjective character restriction,
then the normalization determines the whole correspondence. -/
theorem normalized_eq_of_restriction (hr : IsWeilReciprocity ρ r)
    (hL : IsNormalizedTorusLLC ρ r L) (hM : IsNormalizedTorusLLC ρ r M)
    (hres : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp),
      ∃ (P : CommGroupScheme (Spec (CommRingCat.of F))) (hP : IsInducedTorus P)
        (i : T.toGrp ⟶ P.toGrp), Function.Surjective (restrictRationalCharacter T P hT hP.isTorus i)) :
    L = M := by
  funext T hT
  obtain ⟨P, hP, i, hi⟩ := hres T hT
  let A := toTorusLaw ρ L hL.1
  let B := toTorusLaw ρ M hM.1
  have heq (a : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting) :
      A.assign T hT a = B.assign T hT a := by
    obtain ⟨⟨ψ, hc⟩, hψ⟩ := hi ⟨A.assign T hT a, A.continuous T hT a⟩
    obtain ⟨b, hb⟩ := toTorusLaw_surjective ρ L hL.1 P hP.isTorus ψ hc
    let c := pullParameter ρ hT.isConnectedReductive_of_fieldSplitting
      hP.isTorus.isConnectedReductive_of_fieldSplitting i b
    have ha : A.assign T hT c = A.assign T hT a := by
      apply MonoidHom.ext
      intro x
      rw [A.natural T P hT hP.isTorus i b x]
      change A.assign P hP.isTorus b = ψ at hb
      rw [hb]
      exact DFunLike.congr_fun (congrArg Subtype.val hψ) x
    have hc' : SameParameter ρ c a := (toTorusLaw_assign_eq_iff ρ L hL.1 T hT c a).mp ha
    rw [← ha, ← B.congr T hT c a hc']
    apply MonoidHom.ext
    intro x
    rw [A.natural T P hT hP.isTorus i b x, B.natural T P hT hP.isTorus i b x]
    exact DFunLike.congr_fun (normalized_induced_eq hr hL hM P hP b) _
  refine DFunLike.ext _ _ fun z => DFunLike.ext _ _ fun x => ?_
  rw [← toTorusLaw_assign_symm ρ L hL.1, ← toTorusLaw_assign_symm ρ M hM.1]
  exact DFunLike.congr_fun (heq _) _

/-- Over a characteristic-zero nonarchimedean local field there is at most one
normalized family for any fixed abelianization data. -/
theorem normalized_nonarch_eq [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (hr : IsWeilReciprocity ρ r) (hL : IsNormalizedTorusLLC ρ r L)
    (hM : IsNormalizedTorusLLC ρ r M) : L = M := by
  apply normalized_eq_of_restriction hr hL hM
  intro T hT
  obtain ⟨P, _, i, _, hP, _, hi, _⟩ := inducedTorusResolution F T hT
  exact ⟨P, hP, i, restrictCharacter_surjective T P hT hP.isTorus i hi⟩

omit [TopologicalSpace F] in
/-- Over an algebraically closed field of characteristic zero every torus is induced. -/
theorem induced_of_algClosed [IsAlgClosed F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) : IsInducedTorus T := by
  let U := (CommGroupScheme.baseChange (algebraBaseMap F F)).obj T
  have hs : IsSplitTorus U.toGrp :=
    (hT.baseChange (K := F)).isRelativeTorus.isSplitTorus_of_isAlgClosed
  obtain ⟨_, _⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite hs
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, hs,
    _, Module.Free.chooseBasis ℤ (characterLattice U), ?_⟩
  intro σ i
  have hσ : σ = 1 := Subsingleton.elim _ _
  exact ⟨i, by rw [hσ, map_one]; rfl⟩

/-- Over an algebraically closed field, the induced case already gives uniqueness. -/
theorem normalized_algClosed_eq [IsAlgClosed F]
    (hr : IsWeilReciprocity ρ r) (hL : IsNormalizedTorusLLC ρ r L)
    (hM : IsNormalizedTorusLLC ρ r M) : L = M := by
  funext T hT
  refine DFunLike.ext _ _ fun z => DFunLike.ext _ _ fun x => ?_
  rw [← toTorusLaw_assign_symm ρ L hL.1, ← toTorusLaw_assign_symm ρ M hM.1]
  exact DFunLike.congr_fun (normalized_induced_eq hr hL hM T (induced_of_algClosed T hT) _) _

end Langlands.Endoscopy.TorusLLC
