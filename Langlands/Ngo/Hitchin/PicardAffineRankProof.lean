import Langlands.Ngo.Hitchin.PicardAffineRank
import Langlands.AbelianScheme.ChevalleyDimensionFormulaProof
import Langlands.AbelianScheme.GeometricChevalleyInvarianceProof
import Langlands.GroupScheme.ReducedBaseSmooth.DimensionBridge

/-! # Affine rank from an étale comparison with the stack kernel -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits (pullback)
open scoped CategoryTheory.MonObj CategoryTheory.Obj ENat
open Langlands.GroupScheme Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

set_option maxHeartbeats 800000

namespace PicardKernelComparison

variable {k : Type u} [Field k] {A D G H : GroupScheme (Spec (.of k))}

private theorem toNeutral {i : D ⟶ H} (hi : IsRelativeIdentityComponent H i)
    [ConnectedSpace A.X.left] (g : A ⟶ H) : ∃ a : A ⟶ D, a ≫ i = g := by
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  have h : Set.range g.hom.hom.left ⊆ Set.range i.hom.hom.left := by
    rw [RelativeIdentityComponent.range_eq_connectedComponent hi]
    exact IdentityComponent.range_subset_identitySet H g.hom.hom η[A.X] (IsMonHom.one_hom _)
  exact ⟨_, IdentityComponent.liftHom_fac i g h⟩

private theorem throughKernel (f : G ⟶ H) (g : A ⟶ G) (h : (g ≫ f).hom.hom = 1) :
    ∃ a : A ⟶ kernel f, a ≫ kernelι f = g := by
  let e : A ⟶ Grp.trivial (Over (Spec (.of k))) := 0
  have hw : g ≫ f = e ≫ kernelUnit H := by
    apply Grp.hom_ext
    rw [h]
    change (1 : A.X ⟶ H.X) = e.hom.hom ≫ η[H.X]
    rw [show e.hom.hom = CategoryTheory.CartesianMonoidalCategory.toUnit A.X from
      CategoryTheory.CartesianMonoidalCategory.toUnit_unique _ _]
    rfl
  exact ⟨pullback.lift g e hw, pullback.lift_fst _ _ _⟩

private theorem factorAffine [Smooth A.X.hom] [IsAffineHom A.X.hom] [ConnectedSpace A.X.left]
    [IsCommMonObj H.X] (f : G ⟶ H) {i : D ⟶ H} (hi : IsRelativeIdentityComponent H i)
    (hp : IsProper D.X.hom) (g : A ⟶ G) : ∃ a : A ⟶ kernel f, a ≫ kernelι f = g := by
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have : IsCommMonObj D.X := isCommMonObj_of_mono i
  obtain ⟨b, hb⟩ := toNeutral hi (g ≫ f)
  apply throughKernel
  rw [← hb, eq_one_of_smooth_connected_affine_of_proper b]
  change (1 : A.X ⟶ D.X) ≫ i.hom.hom = 1
  exact CategoryTheory.MonObj.one_comp _

private theorem monoOfUnderlying (i : D ⟶ G) [Mono i.hom.hom] : Mono i where
  right_cancellation _ _ h := Grp.hom_ext _ _
    ((cancel_mono i.hom.hom).mp (congrArg (fun a => a.hom.hom) h))

private def subgroupIso (x : A ⟶ G) (y : D ⟶ G) [Mono x] [Mono y]
    (a : A ⟶ D) (b : D ⟶ A) (ha : a ≫ y = x) (hb : b ≫ x = y) : A ≅ D where
  hom := a
  inv := b
  hom_inv_id := (cancel_mono x).mp (by rw [Category.assoc, hb, ha, Category.id_comp])
  inv_hom_id := (cancel_mono y).mp (by rw [Category.assoc, ha, hb, Category.id_comp])

/-- The connected affine kernel of a proper quotient of the neutral component
is the identity component of the entire affine kernel. -/
private theorem compareKernels {B : GroupScheme (Spec (.of k))}
    [IsCommMonObj H.X] [IsCommMonObj B.X] [IsProper B.X.hom]
    (f : G ⟶ H) [Smooth (kernel f).X.hom] [IsAffineHom (kernel f).X.hom]
    (hH : ∃ (C : GroupScheme (Spec (.of k))) (j : C ⟶ H),
      IsRelativeIdentityComponent H j ∧ IsProper C.X.hom)
    {i : D ⟶ G} (hi : IsRelativeIdentityComponent G i)
    (q : D ⟶ B) [Smooth (kernel q).X.hom] [IsAffineHom (kernel q).X.hom]
    [ConnectedSpace (kernel q).X.left] :
    Nonempty (kernel q ≅ identityComponent (kernel f)) := by
  obtain ⟨C, j, hj, hp⟩ := hH
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have : Mono i := monoOfUnderlying i
  have : Mono (kernelι q) := monoOfUnderlying _
  have : Mono (kernelι f) := monoOfUnderlying _
  obtain ⟨a, ha⟩ := factorAffine f hj hp (kernelι q ≫ i)
  obtain ⟨b, hb⟩ := toNeutral hi (identityComponentι (kernel f) ≫ kernelι f)
  obtain ⟨c, hc⟩ := throughKernel q b (by
    rw [eq_one_of_smooth_connected_affine_of_proper (b ≫ q)]
    rfl)
  refine ⟨subgroupIso (kernelι q ≫ i) (identityComponentι (kernel f) ≫ kernelι f)
    (IdentityComponent.factor (kernel f) a) c ?_ ?_⟩
  · rw [← Category.assoc, IdentityComponent.factor_identityComponentι, ha]
  · rw [← Category.assoc, hc, hb]

private theorem etaleDimension {d : ℕ} (e : A ⟶ G) (he : Etale e.hom.hom.left)
    (hd : SmoothOfRelativeDimension d G.X.hom) : SmoothOfRelativeDimension d A.X.hom := by
  rw [← Over.w e.hom.hom]
  simpa only [zero_add] using
    (inferInstance : SmoothOfRelativeDimension (0 + d) (e.hom.hom.left ≫ G.X.hom))

variable [IsAlgClosed k]

/-- A smooth affine kernel computes the affine rank when the target has proper
neutral component. There is no surjectivity hypothesis on the homomorphism. -/
theorem affineRank_eq_of_affineKernel {P : CommGroupScheme (Spec (.of k))}
    [IsCommMonObj H.X] (f : P.toGrp ⟶ H)
    (hH : ∃ (C : GroupScheme (Spec (.of k))) (j : C ⟶ H),
      IsRelativeIdentityComponent H j ∧ IsProper C.X.hom)
    (ha : IsAffineHom (kernel f).X.hom) {n : ℕ}
    (hn : SmoothOfRelativeDimension n (kernel f).X.hom)
    {a d : ℕ} (h : HasChevalleyRanks P a d) : d = n := by
  obtain ⟨D, i, hi, B, q, -, -, hd, hf, hc⟩ := h
  let g := CommGroupScheme.groupHom q
  have : Smooth (kernel f).X.hom := SmoothOfRelativeDimension.smooth n _
  have : Smooth (kernel g).X.hom := SmoothOfRelativeDimension.smooth d _
  have : IsAffineHom (kernel g).X.hom := hf
  have : ConnectedSpace (kernel g).X.left := hc
  obtain ⟨e⟩ := compareKernels f hH hi g
  have h₀ := etaleDimension (identityComponentι (kernel f)) inferInstance hn
  exact RelativeRoot.relativeDimension_eq _ hd (GeometricChevalley.dimension_iso e h₀)

theorem hasGlobalDefect {X : Over (Spec (.of k))} {J K : CommGroupScheme X.left}
    {j : J ⟶ K} {P : UnframedPicardRepresentation X J} {Q : UnframedPicardRepresentation X K}
    {R : PicardKernelRepresentation X j} (E : PicardKernelComparison X j P Q R)
    {a d : ℕ} (h : HasChevalleyRanks P.group a d) : HasGlobalDefect X j d := by
  obtain ⟨n, hn⟩ := E.smoothKernel
  have he := affineRank_eq_of_affineKernel E.extend E.properNeutral E.affineKernel hn h
  have hR : SmoothOfRelativeDimension n R.group.X.hom := etaleDimension E.forget E.etale hn
  have : Nonempty R.group.X.left := ⟨η[R.group.X].left (IsLocalRing.closedPoint k)⟩
  rw [he]
  exact ⟨R, ReducedBaseSmooth.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    k R.group.X.left R.group.X.hom n⟩

end PicardKernelComparison

theorem picardAffineRankComparison : PicardAffineRankComparisonStatement.{u} := by
  intro k _ _ X J K j P Q R E d
  constructor
  · intro hd
    obtain ⟨a, t, h⟩ := exists_chevalleyRanks P.group P.smooth
    rw [hd.unique (E.hasGlobalDefect h)]
    exact ⟨a, h⟩
  · rintro ⟨a, h⟩
    exact E.hasGlobalDefect h

theorem PicardKernelComparison.hasPicardAffineRank {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (.of k))} {J K : CommGroupScheme X.left} {j : J ⟶ K}
    {P : UnframedPicardRepresentation X J} {Q : UnframedPicardRepresentation X K}
    {R : PicardKernelRepresentation X j} (E : PicardKernelComparison X j P Q R)
    {d : ℕ} (h : HasGlobalDefect X j d) : HasPicardAffineRank X J d :=
  ⟨P, (picardAffineRankComparison k X J K j P Q R E d).mp h⟩

end Langlands.Ngo.Hitchin
