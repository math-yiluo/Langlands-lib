import Langlands.Ngo.Hitchin.CameralPicardRank
import Langlands.Ngo.Hitchin.FramingRankProof
import Langlands.Ngo.Hitchin.PicardKernelMapsProof
import Langlands.Ngo.Hitchin.PicardAffineRankProof
import Langlands.AlgebraicGeometry.FiniteFreeQuasiAffineQuotient
import Langlands.AlgebraicGeometry.SmoothEtaleSourceDescentProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothDimensionRestrictions
import Langlands.AlgebraicGeometry.ClosedRationalPoints
import Langlands.GroupScheme.TranslationLaws

/-! # Descent from the smooth group of reductions -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.AbelianScheme
open Langlands.AlgebraicGeometry.SchemeFiberGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace Langlands.Ngo.Hitchin
namespace PicardKernelComparison

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The dimension of each component of a smooth group over an algebraically closed
field is the local dimension at the identity, by translation. -/
theorem uniform_dimension (G : GroupScheme (Spec (.of k))) (h : Smooth G.X.hom) :
    ∃ n : ℕ, SmoothOfRelativeDimension n G.X.hom := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  let u := (1 : Over.mk (𝟙 (Spec (.of k))) ⟶ G.X).left (IsLocalRing.closedPoint k)
  have aux (c : _root_.ConnectedComponents G.X.left) : ∃ m : ℕ,
      SmoothOfRelativeDimension m (componentι G.X.left c ≫ G.X.hom) ∧
      relativeTopologicalKrullDimAt G.X.hom u = (m : WithBot ℕ∞) := by
    let T : Over (Spec (.of k)) := Over.mk (componentι G.X.left c ≫ G.X.hom)
    let i : T ⟶ G.X := Over.homMk (componentι G.X.left c) rfl
    have ht : Smooth T.hom := inferInstanceAs (Smooth (componentι G.X.left c ≫ G.X.hom))
    obtain ⟨m, hm⟩ := smoothConnectedRelativeDimension (componentScheme G.X.left c) _ T.hom ht
      inferInstance
    refine ⟨m,hm,?_⟩
    obtain ⟨z,_⟩ := ClosedRationalPoints.exists_rationalPoint_mem (X := T) ⊤
      ⟨Classical.arbitrary (componentScheme G.X.left c), trivial⟩
    let t := CommonAffine.translationIso G (z ≫ i)⁻¹
    have hu : t.hom.left (i.left (z.left (IsLocalRing.closedPoint k))) = u := by
      have e : (z ≫ i) ≫ t.hom = 1 := (CommonAffine.section_comp_translation G _ _).trans
        (inv_mul_cancel _)
      exact congrArg (fun r => r.left (IsLocalRing.closedPoint k)) e
    have a := relativeTopologicalKrullDimAt_etale_source t.hom.left G.X.hom
      (i.left (z.left (IsLocalRing.closedPoint k)))
    rw [Over.w t.hom, hu] at a
    have b := relativeTopologicalKrullDimAt_etale_source (componentι G.X.left c) G.X.hom
      (z.left (IsLocalRing.closedPoint k))
    exact a.symm.trans (b.symm.trans ((hasPureDimensionFibers_iff_relativeTopologicalKrullDimAt_eq
      T.hom m).mp (smoothPureDimension.2 _ _ _ m hm) _))
  obtain ⟨n,_,hn⟩ := aux (_root_.ConnectedComponents.mk u)
  refine ⟨n, ?_⟩
  apply IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension.{u} n)
    (componentOpenCover G.X.left)
  intro c
  obtain ⟨m,hm,he⟩ := aux c
  have hmn : m = n := by exact_mod_cast he.symm.trans hn
  exact hmn ▸ hm

/-- The affine group of reductions covers the ordinary kernel. Affineness and
smoothness descend along the cover. -/
theorem of_finiteEtale {Y : Over (Spec (.of k))} {J K : CommGroupScheme Y.left}
    [IsAffineHom J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]
    {j : J ⟶ K} (P : UnframedPicardRepresentation Y J) (Q : UnframedPicardRepresentation Y K)
    (R : PicardKernelRepresentation Y j) (hR : Smooth R.group.X.hom)
    (hp : ProperNeutralPicard Q) (h : FiniteEtalePicardReduction j P Q) :
    Nonempty (PicardKernelComparison Y j P Q R) := by
  obtain ⟨e,he,hr⟩ := picardKernelMaps k Y J K j P Q
  obtain ⟨r,hr⟩ := hr R
  obtain ⟨hf,het,hs⟩ := h e he R r hr
  have := R.affine
  have : IsAffine R.group.X.left := isAffine_of_isAffineHom R.group.X.hom
  have : IsAffine (kernel e).X.left :=
    FiniteLocallyFreeQuotient.isAffine_of_finite_flat_surjective r.hom.hom.left
  have : Smooth (r.hom.hom.left ≫ (kernel e).X.hom) := by rw [Over.w]; exact hR
  have hm := smooth_of_smooth_of_surjective_of_smooth_comp r.hom.hom.left (kernel e).X.hom
  exact ⟨⟨e,he,hp,inferInstance,uniform_dimension (kernel e) hm,r,hr,het⟩⟩

end PicardKernelComparison

/-- The correction is the dimension of the actual marking group, since it maps
étale to the kernel of the projection forgetting the frame. -/
theorem HasFramingProjection.ranks {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω]
    {X : Over (Spec (.of k))} {C : Over X.left} {J₀ : CommGroupScheme C.left}
    {t : Spec (.of Ω) ⟶ Spec (.of k)} {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
    {P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t))) (centralizer X J₀ p)}
    {E : RigidifiedRepresentation X J₀ p x} (h : HasFramingProjection X J₀ p x P E)
    {a d : ℕ} (hP : HasChevalleyRanks P.group a d) :
    ∃ r : ℕ, SmoothOfRelativeDimension r (markedGroup X J₀ p x).X.hom ∧
      HasChevalleyRanks E.group a (r + d) := by
  obtain ⟨f,_,hf,⟨r,hr⟩,q,hq⟩ := h
  have hk : SmoothOfRelativeDimension r (kernel f).X.hom :=
    MorphismProperty.of_isPullback (kernel_isPullback_scheme f) hr
  have hm : SmoothOfRelativeDimension r (markedGroup X J₀ p x).X.hom := by
    rw [← Over.w q.hom.hom]
    simpa only [zero_add] using (inferInstance :
      SmoothOfRelativeDimension (0 + r) (q.hom.hom.left ≫ (kernel f).X.hom))
  obtain ⟨b,s,hE⟩ := exists_chevalleyRanks E.group E.smooth
  obtain ⟨rfl,rfl⟩ := framingRank Ω E.group P.group E.smooth P.smooth f r hf hr b s a d hE hP
  exact ⟨r,hm,hE⟩

end Langlands.Ngo.Hitchin
