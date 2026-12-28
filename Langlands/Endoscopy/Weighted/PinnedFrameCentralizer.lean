import Langlands.Endoscopy.Weighted.PinnedFrameCount
import Langlands.Endoscopy.Weighted.DiagramFrameCommon
import Langlands.Endoscopy.Weighted.AmbientTwist

/-! # Ambient connected centralizers at the surviving frame twists -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget.CompactFamily
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  (K : W.CompactFamily j hp I x Q)
local notation "ι₀" => twistRationalMap F D.G
local notation "R₀" => J.originChart L
local notation "T₀" => K.parameter.residual.twist
local notation "B₀" => space T
local notation "ℓ" => K.realization.levi

/-- Common representatives and model comparisons at an arbitrary survivor. -/
theorem exists_common (hn : D.HasRootNorms) (i : {k // K.pairs.survives k}) :
    Nonempty (Common K.realization i) := by
  have decomp := pinnedDecomposition T _ (corootCorrection T J.coroot) L
  have := decomp.topological
  have := decomp.separated
  exact K.realization.exists_common (D.bounds_of_norms T hn).1 (J.position L).1 i

variable {K} {i : {k // K.pairs.survives k}} (S : Common K.realization i)
  (k : {k // K.pairs.survives k})
local notation "ηₖ" => TwistedSpace.conj (space T) (K.pairs.t k.val)⁻¹ K.parameter.residual.twist.base
local notation "Wₖ" => S.model k

/-- The ambient centralizer and the embedding of the prescribed target
model. No Lie vector at the twist is required. -/
structure Attached where
  point : CentralizerPoint T ((R₀).i.comp E.ambient.toMonoidHom) ((R₀).x ∘ E.space)
  coordinate : (B₀).left (ι₀ point.x) (T₀).origin = ηₖ
  origin : E.space point.point = (ℓ).point (ηₖ)
  adjoint : point.leviAdjoint = (Wₖ).δ
  models : AmbientTwist.Models (Wₖ) point

private theorem adjoint_at (u : rationalPoints D.G)
    (hu : (B₀).left (ι₀ u) (T₀).origin = ηₖ) : Aut.of (T.δM ≪≫ D.G.innerIso u) = (Wₖ).δ := by
  have : Smooth D.G.X.hom := D.redG.smooth
  have h := (Wₖ).action
  rw [S.source.point, ← hu, K.parameter.residual.origin, C.origin] at h
  have he := action_coordinate (β := Aut.of T.δM) (action_one T) u
  exact Aut.ext (Iso.ext (hom_ext_sepClosure (fun z => DFunLike.congr_fun (he.symm.trans h) z)))

/-- Build the fixed groups at the torsion point itself, using the ambient
finite order condition of the row and its integral Levi coordinate. -/
theorem exists_attached : Nonempty (Attached S k) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := K.pairs.integral _ k.property
  have hor : E.space (A.left (rationalPoints.map m u) U.origin) = (ℓ).point (ηₖ) := by
    let y := P.L.P.left (J.group u) J.base
    have hy : J.geometric C.O y = ηₖ := by
      unfold y
      rw [J.geometric_left, J.extend_group, J.geometric_base, ← K.parameter.residual.origin]
      exact he
    rw [← hy]
    change _ = (ℓ).point ((W.frames hp).diagram.coordinates.geometric y)
    rw [K.realization.chart.point]
    unfold y
    rw [J.incl, J.point, E.left, J.origin]
    rfl
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  obtain ⟨D', f, hf, -, hs, ha⟩ := exists_smooth_fixed (T.δ ≪≫ G.innerIso (rationalPoints.map m u))
  have hr : TwistedRealization A ((R₀).i.comp E.ambient.toMonoidHom) ((R₀).x ∘ E.space) := by
    refine ⟨(R₀).compatible.embedding.comp E.ambient.toHomeomorph.isClosedEmbedding, ?_, ?_⟩
    · intro g ξ
      simp only [Function.comp_apply, E.left, (R₀).compatible.left]
      rfl
    · intro ξ g
      simp only [Function.comp_apply, E.right, (R₀).compatible.right]
      rfl
  have hfin := K.realization.chart.torsion _ (K.pairs.reps.mem k.val)
  rw [← hor] at hfin
  let p : CentralizerPoint T ((R₀).i.comp E.ambient.toMonoidHom) ((R₀).x ∘ E.space) :=
    ⟨hr, u, J.model ▸ hu, hfin, D', hs, ha, f, hf⟩
  have had : p.leviAdjoint = (Wₖ).δ := adjoint_at S k u he
  have hfixed : IsConnectedFixed p.leviAdjoint (Wₖ).j := had.symm ▸ (Wₖ).fixed
  have ht : IsIntersectedModel (Wₖ).j (Wₖ).target T.levi := J.model ▸ (Wₖ).second
  obtain ⟨N, l, t, hs₁, ht₁, ht₂, hc, hm, h₁, h₂, h₃, h₄⟩ :=
    ((diagramCentralizerModels T p).2.2 _ _ hfixed).2 _ ht
  exact ⟨⟨p, he, hor, had, ⟨N, l, t, hs₁, ht₁, ht₂, hc, hm, h₁, h₂, h₃, h₄⟩⟩⟩

namespace Attached
variable {S k} (N : Attached S k)

/-- The cocharacter of the chosen maximally split torus cuts out the
original parabolic and its intersection with the ambient centralizer. -/
theorem face :
    let p := (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map T.p ≫ T.ambient.genericIso.hom
    ∃ ν : cocharacterLattice N.models.model.torus,
      let χ := CommGroupScheme.groupHom ν ≫ N.models.model.t
      Dynamic.parabolic (χ ≫ N.point.incl) = SubgroupFunctor.range p ∧
      Dynamic.centralizer (χ ≫ N.point.incl) = SubgroupFunctor.range m ∧
      Dynamic.parabolic χ = (SubgroupFunctor.range p).comap N.point.incl ∧
      (Dynamic.centralizer χ).IsRepresentedBy N.models.incl ∧
      SubgroupFunctor.range N.models.incl = (SubgroupFunctor.range m).comap N.point.incl := by
  obtain ⟨ν, hp, hz, hq, hl, hr⟩ := diagramCentralizerFace T N.point N.models.model
  have hf : IsConnectedFixed N.point.leviAdjoint (Wₖ).j := N.adjoint.symm ▸ (Wₖ).fixed
  have h := hr _ hf _ N.models.square
  exact ⟨ν, hp, hz, hq, h, h.2.trans hl⟩

/-- The rational map through the ambient centralizer factors through
the very same Levi map used in the matching family. -/
theorem factor :
    (E.ambient.toMonoidHom.comp (rationalPoints.map N.point.incl)).comp
      (rationalPoints.map N.models.incl) = (ℓ).f.comp (rationalPoints.map (Wₖ).j) := by
  have he : E.ambient.toMonoidHom.comp (rationalPoints.map m) = (ℓ).f :=
    MonoidHom.ext fun u => (K.realization.chart.group u).symm
  rw [← he]
  ext z
  simp only [MonoidHom.comp_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    N.models.square]

/-- The same embedding in coordinates of the common source model. -/
def large : S.source.twist.D ⟶ N.point.D := (Wₖ).q.hom ≫ N.models.incl

theorem large_factor :
    (E.ambient.toMonoidHom.comp (rationalPoints.map N.point.incl)).comp
      (rationalPoints.map N.large) =
    (ℓ).f.comp (rationalPoints.map ((Wₖ).corrected (Iso.refl _))) := by
  rw [DiagramIntegralTwist.corrected, Iso.refl_hom, Category.id_comp, ← (Wₖ).square]
  ext z
  have h := DFunLike.congr_fun N.factor (rationalPoints.map (Wₖ).q.hom z)
  simpa only [large, MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom,
    Category.assoc] using h

/-- Passing to rational points gives exactly the subgroup in the
surviving family, without changing the numbering. -/
theorem neutral_range {b : Fin (Nat.card {k // K.pairs.survives k})}
    (N : Attached S (S.z b)) :
    ((E.ambient.toMonoidHom.comp (rationalPoints.map N.point.incl)).comp
      (rationalPoints.map N.large)).range = S.family.classes.N b := by
  have : IsAffineHom S.source.twist.D.X.hom := S.source.red.isAffineHom
  have : IsAffine S.source.twist.D.X.left := isAffine_of_isAffineHom S.source.twist.D.X.hom
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  rw [N.large_factor, ← MonoidHom.map_range, DiagramIntegralTwist.corrected_range,
    (S.family.groups b).2]
  unfold rationalTwistSubgroup
  rw [S.source.neutral, Subgroup.map_map]
  congr 3
  change (MulAut.conj (K.pairs.t (S.z b).val * (K.pairs.t i.val)⁻¹) *
    MulAut.conj (K.pairs.t i.val)).toMonoidHom = _
  rw [← map_mul, inv_mul_cancel_right]
  rfl

end Attached
end PinnedLevi.GeometricTarget.CompactFamily
end Langlands.Endoscopy.Weighted.Unramified
