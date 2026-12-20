import Langlands.Endoscopy.Weighted.PinnedLogarithm
import Langlands.Endoscopy.Weighted.LocalExponentialProof
import Langlands.Endoscopy.Weighted.JordanLogarithmProof
import Langlands.Endoscopy.Weighted.JordanUnitProof
import Langlands.Endoscopy.Weighted.PinnedDecompositionProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.Weighted.HyperspecialExponentialProof

/-! # Exponential coordinates and comparison of integral lattices -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u v w

namespace PinnedLogarithm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
attribute [local instance] twistedLeviTopology
variable {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H}

private theorem neutral (Q : CentralizerPoint T i j) :
    IsConnectedFixed (chartAutomorphism B U.origin (Aut.of T.δ) Q.point) Q.incl := by
  change IsConnectedFixed (Aut.of (T.δ ≪≫ G.innerIso ((B.chart U.origin).symm
    (B.chart U.origin (rationalPoints.map m Q.x))))) Q.incl
  rw [Equiv.symm_apply_apply]
  exact ⟨inferInstance, Q.fixed, Q.fix, identityComponentι Q.fixed, Q.represents, inferInstance, rfl⟩

private theorem levi (he : LocalExponentialStatement.{u}) (r : IsLeviDecomposition T i j)
    {δ ξ : X} {g : rationalPoints G} (h : IsTwistedJordan (residueChar F) B j δ ξ g)
    (hm : (B.chart U.origin).symm δ ∈ (rationalPoints.map m).range) :
    letI : IsAffineHom M.X.hom := T.isConnectedReductive_levi.isAffineHom
    ∃! Z, IsSubgroupLog m g Z ∧ IsExponentialJordan B j δ ξ (Lie.targetMapLinear m F Z) := by
  have : CharZero F := T.charZero
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  have : IsAffineHom M.X.hom := T.isConnectedReductive_levi.isAffineHom
  have : IsClosedImmersion m.hom.hom.left := T.isClosedSubgroup_hom
  have hf : IsClosedEmbedding (rationalPoints.map m) := isClosedEmbedding_rationalPointMap F m.hom.hom
  obtain ⟨y, rfl⟩ := ((r.factors δ ξ g h).2.2.2 hm).1
  have hu : IsTopUnipotent (residueChar F) y := by
    have hg := h.unipotent
    unfold IsTopUnipotent at hg ⊢
    rw [hf.isEmbedding.tendsto_nhds_iff]
    simpa [Function.comp_def, map_pow, map_one] using hg
  obtain ⟨hn, hmexp, hb⟩ := (exponentialNaturality F G).1 M m
  have hbM := hb inferInstance T.isClosedSubgroup_hom T.bound
  obtain ⟨Z, ⟨hZ, hz⟩, uniq⟩ := (he F M T.isConnectedReductive_levi hbM).2 y hu
  refine ⟨Z, ⟨⟨hZ, y, hz, rfl⟩, hn Z hZ, _, hmexp Z y hz, h⟩, ?_⟩
  rintro W ⟨⟨hw, z, hez, hzy⟩, _⟩
  exact uniq W ⟨hw, hf.injective hzy ▸ hez⟩

private theorem compare [CharZero F] {D : GroupScheme (Spec (CommRingCat.of F))}
    (hD : IsConnectedReductive D) [IsAffineHom D.X.hom] (hb : WaldspurgerGroupBound F D)
    (N N' : LocalFieldIntegralModel F D) (hN : IsReductive N.group) (hN' : IsReductive N'.group)
    (hi : N.integralPoints = N'.integralPoints) (x : rationalPoints D)
    {Y : Additive (lieKernel D F)} (hY : IsTopNilpotent D Y)
    {d : rationalPoints D} (hd : IsLieExponential D Y d) :
    letI := rationalAdjointAction D
    (hyperspecialLattice N).indicator (fun _ => (1 : ℂ)) (x • Y) =
      (hyperspecialLattice N').indicator (fun _ => (1 : ℂ)) (x • Y) := by
  classical
  let := rationalAdjointAction D
  have he := (exponentialNaturality F D).2 x Y
  have eq : x • Y ∈ hyperspecialLattice N ↔ x • Y ∈ hyperspecialLattice N' := by
    exact (hyperspecialExponential F D hD N hN hb _ _ (he.1 hY) (he.2 d hd)).trans
      ((SetLike.ext_iff.mp hi _).trans
        (hyperspecialExponential F D hD N' hN' hb _ _ (he.1 hY) (he.2 d hd)).symm)
  simp only [Set.indicator, eq]

set_option maxHeartbeats 700000 in
private theorem combine (he : LocalExponentialStatement.{u})
    (hlog : JordanLogarithmStatement.{u,v,w}) (hunit : JordanUnitStatement.{u,v,w})
    (r : IsLeviDecomposition T i j) : HasExponentialDecomposition T i j := by
  have : CharZero F := T.charZero
  let := rationalAdjointAction G
  have heG := (he F G T.isConnectedReductive_ambient T.bound).2
  refine ⟨?_, ?_, neutral, ?_⟩
  · intro δ hδ
    obtain ⟨ξ, g, h⟩ := r.exists_factors δ hδ
    obtain ⟨Y, ⟨hY, hy⟩, uniq⟩ := heG g h.unipotent
    refine ⟨(ξ,Y), ⟨hY, g, hy, h⟩, ?_⟩
    rintro ⟨ξ', Y'⟩ ⟨hY', g', hy', h'⟩
    obtain ⟨e, eg⟩ := (r.factors δ ξ g h).1 ξ' g' h'
    exact Prod.ext e.symm (uniq Y' ⟨hY', eg.symm ▸ hy'⟩)
  · rintro δ ξ Y ⟨hY, g, hy, h⟩ x
    have hx := (exponentialNaturality F G).2 x⁻¹ Y
    refine ⟨hx.1 hY, x⁻¹ * g * x, ?_, (r.factors δ ξ g h).2.1 x⟩
    have hxg := hx.2 g hy
    rw [inv_inv] at hxg
    exact hxg
  intro δ ξ g h
  let α := chartAutomorphism B U.origin (Aut.of T.δ) ξ
  obtain ⟨ha, hint⟩ := r.action ξ
  obtain ⟨_, hex, hDall⟩ := hlog F G T.isConnectedReductive_ambient T.bound B i j
    r.realization δ ξ g h α ha
  refine ⟨levi he r h, hex, ?_⟩
  intro D k hk
  obtain ⟨_, hD, hf, hbD, _, hu, hall⟩ := hDall D k hk
  have : IsAffineHom D.X.hom := hD.isAffineHom
  let := rationalAdjointAction D
  refine ⟨hD, hf, hu, ?_⟩
  intro Y hY
  obtain ⟨hn, hexp, hstab⟩ := hall Y hY
  refine ⟨⟨hn, g, hexp, h⟩, ?_, hstab, ?_⟩
  · rw [T.level]
    exact hyperspecialExponential F G T.isConnectedReductive_ambient T.ambient T.redG T.bound _ _ hn hexp
  intro hξ
  obtain ⟨_, _, hsupp, _, N, _, hN, _, hi, htest⟩ := hunit F G T.isConnectedReductive_ambient
    T.ambient T.redG T.bound B U T.level i j r.realization δ ξ g h hξ α ha (hint hξ) D k hk
  obtain ⟨hc, hle, hind, _, _⟩ := htest Y hY
  refine ⟨hc, hle, hsupp, ?_⟩
  intro N' hN' hi'
  obtain ⟨htn, d, hd, hdg⟩ := hY
  constructor
  · have eq := hyperspecialExponential F D hD N' hN' hbD _ _ htn hd
    exact eq.trans ((SetLike.ext_iff.mp hi'.symm d).trans (by rw [Subgroup.mem_comap, hdg]))
  · intro x
    exact (hind x).trans (compare hD hbD N N' hN hN' (hi.trans hi') x⁻¹ htn hd)

end PinnedLogarithm

/-- Combine the exponential graph and fixed-point comparisons with the pinned chart. -/
theorem pinnedLogarithmOfJordan (he : LocalExponentialStatement.{u})
    (hlog : JordanLogarithmStatement.{u,v,u}) (hunit : JordanUnitStatement.{u,v,u}) :
    PinnedLogarithmStatement.{u,v} := by
  intro F _ _ _ _ G M _ X B U m T b hb P
  let := P.topology
  exact PinnedLogarithm.combine he hlog hunit (pinnedDecomposition T b hb P)

/-- Exponential coordinates and the integral test in the finite pinned chart. -/
theorem pinnedLogarithm : PinnedLogarithmStatement.{u, v} :=
  pinnedLogarithmOfJordan localExponential jordanLogarithm jordanUnit

end Langlands.Endoscopy.Weighted
