import Langlands.Endoscopy.Weighted.PinnedDecomposition
import Langlands.Endoscopy.Weighted.FinitePinnedChartProof
import Langlands.Endoscopy.Weighted.PinnedJordanProof
import Langlands.Endoscopy.Weighted.ShiftCentralizer
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Rational factors and the integral Levi coordinate -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology ValuativeRel
open scoped CategoryTheory.MonObj SemidirectProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField
  Langlands.AlgebraicGeometry.PointTopology

universe u v w

namespace PinnedDecomposition

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
attribute [local instance] twistedLeviTopology
variable {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  (T : TwistedLeviModel B U m)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem in_level (ξ : X) (h : U.test B ξ ≠ 0) : (B.chart U.origin).symm ξ ∈ U.K := by
  classical
  have hm : ∃ a ∈ U.K, B.left a U.origin = ξ := by
    simpa [TwistedUnit.test, Set.indicator] using h
  obtain ⟨a, ha, rfl⟩ := hm
  change (B.chart U.origin).symm (B.chart U.origin a) ∈ U.K
  simpa using ha

private theorem action (ξ : X) :
    let α := chartAutomorphism B U.origin (Aut.of T.δ) ξ
    (∀ x, rationalPoints.map α.asIso.hom x = B.ad ξ x) ∧
    (U.test B ξ ≠ 0 → ∃ f : T.ambient.Hom T.ambient α.asIso.hom, IsIso f.hom) := by
  obtain ⟨g, rfl⟩ := (B.chart U.origin).surjective ξ
  change (∀ x, rationalPoints.map (T.δ ≪≫ G.innerIso ((B.chart U.origin).symm
    (B.chart U.origin g))).hom x = B.ad (B.left g U.origin) x) ∧ _
  constructor
  · intro x
    rw [Equiv.symm_apply_apply]
    have hc : rationalPoints.map (T.δ ≪≫ G.innerIso g).hom x =
        rationalPoints.map (G.innerIso g).hom (rationalPoints.map T.δ.hom x) := by
      simp only [Iso.trans_hom, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rw [hc, rationalPoints_map_innerIso, ← rationalPoints.mapEquiv_apply, T.origin, B.ad_left]
    rfl
  · intro h
    have hg := in_level _ h
    rw [Equiv.symm_apply_apply, T.level] at hg
    change ∃ f : T.ambient.Hom T.ambient
      (T.δ ≪≫ G.innerIso ((B.chart U.origin).symm (B.chart U.origin g))).hom, IsIso f.hom
    rw [Equiv.symm_apply_apply]
    obtain ⟨s, rfl⟩ := hg
    let inner : T.ambient.Hom T.ambient (G.innerIso (T.ambient.integralPointMap s)).hom :=
      ⟨(T.ambient.group.innerIso s).hom, by
        rw [baseChange_innerIso_hom, innerIso_hom_comp]
        rfl⟩
    exact ⟨T.act.toHom.comp inner, inferInstanceAs (IsIso (T.act.iso ≪≫ T.ambient.group.innerIso s).hom)⟩

private theorem centralizer {H : Type w} [Group H] [TopologicalSpace H] {i : rationalPoints G →* H}
    {j : X → H} (r : TwistedRealization B i j) (ξ : X) (h : U.test B ξ ≠ 0)
    (hm : (B.chart U.origin).symm ξ ∈ (rationalPoints.map m).range)
    (hfin : ∃ n : ℕ, 0 < n ∧ (residueChar F).Coprime n ∧ j ξ ^ n = 1) :
    ∃ Q : CentralizerPoint T i j, Q.point = ξ := by
  have : CharZero F := T.charZero
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  obtain ⟨x, hx⟩ := hm
  have he : B.left (rationalPoints.map m x) U.origin = ξ := by
    rw [hx]
    exact (B.chart U.origin).apply_symm_apply ξ
  have hk : x ∈ T.levi.integralPoints := by
    rw [← T.levelM, Subgroup.mem_comap, hx]
    exact in_level _ h
  obtain ⟨D, k, hkD, _, hs, ha⟩ := exists_smooth_fixed (T.δ ≪≫ G.innerIso (rationalPoints.map m x))
  exact ⟨⟨r, x, hk, he.symm ▸ hfin, D, hs, ha, k, hkD⟩, he⟩

include T in
private theorem closed_levi : IsClosed ((rationalPoints.map m).range : Set (rationalPoints G)) := by
  have : IsAffine M.X.left := by
    have : IsAffineHom M.X.hom := T.isConnectedReductive_levi.isAffineHom
    exact isAffine_of_isAffineHom M.X.hom
  have : IsClosedImmersion m.hom.hom.left := T.isClosedSubgroup_hom
  exact (isClosedEmbedding_rationalPointMap F m.hom.hom).isClosed_range

private theorem valuation_extension (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] :
    letI := LocalField.FiniteExtension.valuativeRel F E
    (valuation F).HasExtension (valuation E) := by
  let := LocalField.FiniteExtension.valuativeRel F E
  refine ⟨?_⟩
  intro x y
  change valuation F x ≤ valuation F y ↔
    valuation E (algebraMap F E x) ≤ valuation E (algebraMap F E y)
  simp only [← Valuation.Compatible.vle_iff_le]
  exact (LocalField.FiniteExtension.algebraMap_vle_iff F E x y).symm

end PinnedDecomposition

set_option maxHeartbeats 800000 in
/-- The chosen finite chart realizes the rational factorization and both restrictions. -/
theorem pinnedDecomposition : PinnedDecompositionStatement.{u,v} := by
  intro F _ _ _ _ G M _ X B U m T b hb P
  have : FiniteDimensional F P.E := P.finite
  have : IsGalois F P.E := P.galois
  let : TopologicalSpace P.E := moduleTopology F P.E
  have : IsModuleTopology F P.E := ⟨rfl⟩
  let := LocalField.FiniteExtension.valuativeRel F P.E
  have : IsNonarchimedeanLocalField P.E := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F P.E
  have : (valuation F).HasExtension (valuation P.E) := PinnedDecomposition.valuation_extension P.E
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine (baseChanged F P.E G).X.left := isAffine_of_isAffineHom (baseChanged F P.E G).X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : TopologicalSpace (rationalPoints (baseChanged F P.E G)) := rationalPointTopology P.E _
  let : TopologicalSpace (Subgroup.zpowers T.pinning.θ) := ⊥
  have : DiscreteTopology (Subgroup.zpowers T.pinning.θ) := ⟨rfl⟩
  let φ := chartAction P.E T.pinning.θ
  let s := chartGenerator T.pinning.θ
  have hφ (c) : Continuous (φ c) :=
    continuous_rationalPointMap P.E ((GroupScheme.baseChange (baseMap F P.E)).map c.val.asIso.hom).hom.hom
  obtain ⟨hK, hM, h⟩ := (finitePinnedChart T).2 P
  have hp := h b hb
  obtain ⟨ht, h₂, hi, _, _⟩ := chartTopology F P.E G φ hφ
  obtain ⟨hl, hr, _, _⟩ := twistedPower F P.E G φ B U.origin P.t s (residueChar F) _ b hp
  have r : TwistedRealization B P.incl P.chart := ⟨hi, hl, hr⟩
  obtain ⟨hex, hf, hu⟩ := pinnedJordan F P.E G φ hφ B U.origin P.t s _ b hp
  refine ⟨ht, h₂, r, hex, ?_, hu U rfl hK, PinnedDecomposition.action T,
    PinnedDecomposition.centralizer T r⟩
  intro δ ξ g hg
  obtain ⟨huniq, hconj, hstab, hsub, _⟩ := hf δ ξ g hg
  exact ⟨huniq, hconj, hstab, hsub _ hM (PinnedDecomposition.closed_levi T)⟩

end Langlands.Endoscopy.Weighted
