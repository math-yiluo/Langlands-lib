import Langlands.BaseChange.Unitary.UnramifiedJacquetDimension
import Langlands.BaseChange.Unitary.RationalRelativeWeylCoordinates
import Langlands.BaseChange.Unitary.PrincipalSeriesBruhatJacquet
import Langlands.BaseChange.Unitary.UnitaryScalarCommutantIrreducibleProof
import Langlands.GroupScheme.Rational.RationalBruhatProof
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness
import Langlands.Representation.Filtration.SubsingletonProof
/-! # Counting generators in the Jacquet support filtration -/

noncomputable section

open CategoryTheory MeasureTheory Filter Topology
open Langlands.Group.RelativeWeyl

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

namespace JacquetDimension

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {T : TorusCoordinates B} {R : RootData T}

private theorem dimension_of_filtration {H : Type u} [Group H] {A : Rep.{u} ℂ H} {n : ℕ}
    (s : ObjectRepFiltration A n) (h : ∀ i, ∃ v : s.gradedRepresentation i,
      ∀ z, ∃ c : ℂ, c • v = z) : Module.Finite ℂ A ∧ Module.finrank ℂ A ≤ n := by
  classical
  choose v hv using h
  choose w hw using fun i => s.gradedProjection_surjective i (v i)
  let b : Fin n → A := fun i => w i
  let S := Submodule.span ℂ (Set.range b)
  have hs (j : Fin (n + 1)) : (s.subrepresentation j).toSubmodule ≤ S := by
    induction j using Fin.induction with
    | zero => rw [s.subrepresentation_zero]; exact bot_le
    | succ i ih =>
      intro x hx
      let y : (s.subrepresentation i.succ).toSubmodule := ⟨x, hx⟩
      obtain ⟨c, hc⟩ := hv i ((s.gradedProjection i).hom y)
      have hz : (s.gradedProjection i).hom (y - c • w i) = 0 := by
        rw [map_sub, map_smul, hw, hc, sub_self]
      have hxy : x - c • b i ∈ S := ih ((s.gradedProjection_eq_zero_iff i _).mp hz)
      exact (S.sub_mem_iff_left (S.smul_mem c (Submodule.subset_span (Set.mem_range_self i)))).mp hxy
  have ht : S = ⊤ := by
    have hl := hs (Fin.last n)
    rw [s.subrepresentation_last] at hl
    exact top_unique hl
  have hf : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_range b)
  have hd : Module.finrank ℂ S ≤ Fintype.card (Fin n) := finrank_range_le_card b
  rw [ht, finrank_top, Fintype.card_fin] at hd
  rw [ht] at hf
  exact ⟨Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := A)), hd⟩

section Orbits

open Aubert.General (geometricCoefficientProjection)

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G]

attribute [local instance] BorelData.locallyCompactSpace_P BorelData.locallyCompactSpace_ker

private theorem orbitGenerator (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection) (x : normalizer B.borel.M)
    (χ : B.UnramifiedCharacter) {V : Rep.{u} ℂ B.borel.M}
    (E : V.ρ.Equiv (twist B.borel.halfModulus (twist B.borel.inverseHalfModulus
      (((Induction.compactInduced (B.stabilizer x)
        (B.orbitCoefficient x χ.smoothCharacter.toSmoothRep)).toCoinvariants
          B.decomposition.projection.ker).comp (Subgroup.inclusion B.decomposition.levi_le))))) :
    ∃ v : V, ∀ z, ∃ c : ℂ, c • v = z := by
  let : MeasurableSpace B.decomposition.projection.ker := _root_.borel _
  have : BorelSpace B.decomposition.projection.ker := ⟨rfl⟩
  let : MeasurableSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype) :=
    _root_.borel _
  have : BorelSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype) := ⟨rfl⟩
  let τ := χ.smoothCharacter.toSmoothRep
  let σ := B.orbitCoefficient x τ
  let σI := σ.comp (B.decomposition.projection.ker.subtype.subgroupComap (B.stabilizer x))
  let e := Induction.splitKernelCompactCoverEquiv B.decomposition.projection
    (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x) (B.levi_mem_stabilizer x)
    B.decomposition.projection_levi hproj (continuous_subtype_val.subtype_mk _)
    (B.isClosed_stabilizer x) (B.compactOpenCover_ker hlim) σ (B.isSmooth_orbitCoefficient hproj x τ)
  let L := (E.trans (twistEquiv _ (twistEquiv _ e))).toLinearEquiv
  refine ⟨L.symm (Representation.Coinvariants.mk σI (1 : ℂ)), fun z => ?_⟩
  obtain ⟨v, hv⟩ := Representation.Coinvariants.mk_surjective σI (L z)
  refine ⟨v, L.injective ?_⟩
  rw [map_smul, L.apply_symm_apply, ← hv, ← map_smul]
  exact congrArg (fun z : ℂ => Representation.Coinvariants.mk σI z) (@mul_one ℂ _ v)

end Orbits

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {M : RationalBorelModel k B}

section Bruhat

open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

private theorem representatives (D : RationalRootModel M R) :
    ∃ r : relativeWeylGroup D.splitInclusion → normalizer B.borel.M,
      Function.Bijective (fun w => DoubleCoset.mk B.borel.P B.borel.P (r w : G)⁻¹) := by
  classical
  obtain ⟨ν, hν, hB⟩ := D.exists_borelCocharacter
  have br := rationalBruhat k M.group M.reductive D.split D.splitInclusion
    D.isMaximalSplitTorus_splitInclusion ν hν
  let P := (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).carrier
    (Over.mk (𝟙 _))
  have hP : P.map M.points.toMonoidHom = B.borel.P := by
    dsimp only [P]
    rw [← hB.2]
    exact M.borel_eq
  have hZ : (centralizerPoints D.splitInclusion).map M.points.toMonoidHom = B.borel.M := by
    rw [← torusCentralizer_carrier_base, ← D.torusCentralizer_splitInclusion.2]
    exact M.torus_eq
  have hn (n : normalizerPoints D.splitInclusion) : M.points n.val ∈ normalizer B.borel.M := by
    rw [← hZ]
    change M.points n.val ∈ Subgroup.normalizer (((centralizerPoints D.splitInclusion).map M.points.toMonoidHom) : Set G)
    rw [← Subgroup.map_equiv_normalizer_eq]
    exact ⟨_, (Subgroup.normal_subgroupOf_iff_le_normalizer
      (centralizerPoints_le_normalizerPoints D.splitInclusion)).mp inferInstance n.property, rfl⟩
  let W := relativeWeylGroup D.splitInclusion
  let n (w : W) : normalizerPoints D.splitInclusion := Quotient.out w
  have hnw (w : W) : (QuotientGroup.mk (n w) : W) = w := Quotient.out_eq w
  let r (w : W) : normalizer B.borel.M := (⟨M.points (n w).val, hn (n w)⟩ : normalizer B.borel.M)⁻¹
  have hr (w : W) : (r w : G)⁻¹ = M.points (n w).val := inv_inv _
  refine ⟨r, ?_, ?_⟩
  · intro w w' he
    simp only [hr] at he
    obtain ⟨p, hp, q, hq, heq⟩ := DoubleCoset.eq.mp he
    rw [← hP] at hp hq
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨q, hq, rfl⟩ := hq
    rw [← hnw w, ← hnw w']
    apply (br.2 (n w) (n w')).mp
    refine ⟨p, hp, q, hq, M.points.injective ?_⟩
    rw [map_mul, map_mul]
    exact heq
  · intro d
    induction d using Quotient.inductionOn with
    | h g =>
      obtain ⟨g, rfl⟩ := M.points.surjective g
      obtain ⟨x, hx, p, hp, q, hq, rfl⟩ := br.1 g
      let a : normalizerPoints D.splitInclusion := ⟨x, hx⟩
      let w : W := QuotientGroup.mk a
      obtain ⟨b, hb, c, hc, he⟩ := (br.2 (n w) a).mpr (hnw w)
      refine ⟨w, ?_⟩
      simp only [hr]
      apply DoubleCoset.eq.mpr
      rw [← hP]
      refine ⟨M.points (p * b), ⟨_, P.mul_mem hp hb, rfl⟩,
        M.points (c * q), ⟨_, P.mul_mem hc hq, rfl⟩, ?_⟩
      change M.points (p * a.val * q) = _
      simp only [he, map_mul, mul_assoc]

end Bruhat

section Assembly

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
  [CompactSpace (Induction.LeftQuotient B.borel.P)]

private theorem fromOrbits (D : RationalRootModel M R)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection) : UnramifiedJacquetDimension R M D := by
  classical
  intro χ
  obtain ⟨rep, hbij⟩ := representatives D
  have : Finite (GroupScheme.relativeWeylGroup D.splitInclusion) :=
    M.reductive.finite_relativeWeylGroup D.splitInclusion D.isMaximalSplitTorus_splitInclusion
  have : Finite (DoubleCoset.Quotient (B.borel.P : Set G) (B.borel.P : Set G)) :=
    Finite.of_surjective _ hbij.2
  obtain ⟨m, ⟨s₀⟩⟩ := Geometric.closedSubgroupOrbitOrdering G B.borel.P B.borel.P
    B.borel.closed_P B.borel.closed_P inferInstance
  obtain ⟨e, s, hs⟩ := s₀.classifiedRepresentatives (fun w => (rep w : G)) hbij
  let τ : SmoothRep.{0, u, 0} ℂ B.borel.M := χ.smoothCharacter.toSmoothRep
  let I := Aubert.General.normalizedInductionFunctor.{u, 0} B.decomposition B.borel.closed_U
  let J := Aubert.General.jacquetFunctor.{u, u} B.decomposition B.borel.closed_U
  let F := Aubert.General.jacquetSupportFiltration.{u, 0} B.decomposition B.borel.closed_U
    B.decomposition B.borel.closed_U s
  let C := CuspidalSupport.objectFiltrationAt (F.twist B.halfCharacter) τ
  let eI : B.principalSeries χ ≅ I.obj τ :=
    B.trivialRadical.normalizedInductionIso B.decomposition rfl
      (Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups B.borel.U
        B.borel.closed_U hlim) τ
  let Φ : (((I ⋙ J ⋙ SmoothRep.toRep) ⋙ B.halfCharacter.twistFunctor).obj τ).ρ.Equiv
      (B.jacquet (B.principalSeries χ)).ρ :=
    (Representation.equivOfIso (B.halfCharacter.twistFunctor.mapIso
      (SmoothRep.toRep.mapIso (J.mapIso eI.symm)))).trans (B.jacquetTwistEquiv _)
  have hcard : m = Nat.card B.W := by
    simpa using Nat.card_congr (e.trans D.relativeWeylEquiv.toEquiv)
  suffices hh : Module.Finite ℂ (B.jacquet (B.principalSeries χ)) ∧
      Module.finrank ℂ (B.jacquet (B.principalSeries χ)) ≤ m from
    ⟨hh.1, hh.2.trans_eq hcard⟩
  apply dimension_of_filtration (LengthTwo.transport Φ C)
  intro i
  refine orbitGenerator hlim hproj (rep (e i)) χ ?_
  refine (C.equivTransportGradedEquiv Φ i).symm.trans ?_
  exact Representation.equivOfIso ((F.twistGradedIso B.halfCharacter i).app τ ≪≫
    B.halfCharacter.twistFunctor.mapIso (B.jacquetOrbitIso hlim hproj s i (rep (e i)) (hs i) τ))

end Assembly

end JacquetDimension

open scoped CategoryTheory.MonObj
open _root_.AlgebraicGeometry (IsAffineHom IsAffine isAffine_of_isAffineHom Smooth)
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General
open Langlands.Aubert.General.RepresentedParabolic (pointImage)
open Langlands.GroupScheme

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The order of the relative Weyl group bounds the Jacquet dimension. -/
theorem unramifiedJacquetDimension (M : RationalBorelModel k B)
    (D : RationalRootModel M R) : UnramifiedJacquetDimension R M D := by
  classical
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : Smooth M.group.X.hom := M.reductive.smooth
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  let : T2Space k := BruhatTits.localField_t2Space k
  let : IsTopologicalGroup (rationalPoints M.group) := rationalPoint_isTopologicalGroup k M.group
  let : T2Space (rationalPoints M.group) := rationalPoint_t2Space k M.group
  let : LocallyCompactSpace (rationalPoints M.group) := rationalPoint_locallyCompactSpace k M.group
  let : NonarchimedeanGroup (rationalPoints M.group) := by
    constructor
    intro V hV
    obtain ⟨K, _, hK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
      (rationalPoints M.group)).mp (BruhatTits.rationalPoint_isLocallyProfinite k M.group)).2 V hV
    exact ⟨K, hK⟩
  let e : rationalPoints M.group ≃ₜ* G :=
    { toMulEquiv := M.points
      continuous_toFun := M.topology.continuous
      continuous_invFun := (M.points.toEquiv.isHomeomorph_iff.mp M.topology).2 }
  let : T2Space G := e.symm.toHomeomorph.isEmbedding.t2Space
  let : SecondCountableTopology (rationalPoints M.group) :=
    RationalPointFamily.reductiveRationalPoint_secondCountable k M.group M.reductive
  let : SecondCountableTopology G := e.symm.toHomeomorph.secondCountableTopology
  let : NonarchimedeanGroup G :=
    NonarchimedeanGroup.nonarchimedean_of_emb e.toMonoidHom e.toHomeomorph.isOpenEmbedding
  have hB := M.isBorelPair.1.isParabolicSubgroup
  let : CompactSpace (Induction.LeftQuotient (pointImage M.borelMap)) :=
    RepresentedParabolic.arbitraryParabolicQuotientCompact k M.group M.reductive
      M.borel M.borelMap hB
  let : CompactSpace (Induction.LeftQuotient B.borel.P) :=
    (Homeomorph.Quotient.congr e.toHomeomorph (fun x y => by
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ pointImage M.borelMap ↔ e y * (e x)⁻¹ ∈ B.borel.P
      rw [← map_inv e, ← map_mul e, ← M.borel_eq]
      exact (Subgroup.mem_map_iff_mem (f := M.points.toMonoidHom)
        M.points.injective).symm)).compactSpace
  have hU (x : rationalPoints M.group) :
      x ∈ pointImage (M.radicalMap ≫ M.borelMap) ↔ e x ∈ B.borel.U := by
    rw [← M.radical_eq]
    exact (Subgroup.mem_map_iff_mem (f := M.points.toMonoidHom) M.points.injective).symm
  let eU := subgroupEquivOfMem e (pointImage (M.radicalMap ≫ M.borelMap)) B.borel.U hU
  have hUc : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U := by
    intro C hC
    obtain ⟨K, hK, hCK⟩ := RepresentedParabolic.isLimitOfCompactSubgroups_pointImage_radical
      M.borelMap M.radicalMap hB.isClosedSubgroup M.isRadical.1 (eU.symm '' C)
      (hC.image eU.symm.continuous)
    refine ⟨K.map eU.toMonoidHom, hK.image eU.continuous, ?_⟩
    intro x hx
    exact ⟨eU.symm x, hCK ⟨x, hx, rfl⟩, eU.apply_symm_apply x⟩
  apply JacquetDimension.fromOrbits D hUc
  rw [B.borel.isSemidirectDecomposition_projection B.decomposition]
  exact KazhdanPatterson.continuous_triple_projection B.borel

end Langlands.BaseChange.Unitary.PrincipalSeries
