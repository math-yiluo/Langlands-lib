import Langlands.Ngo.Hitchin.PointedPicardSheaves
import Langlands.Ngo.Hitchin.CocharacterInterpolationProof
import Langlands.Ngo.Hitchin.ComponentSheavesProof
import Langlands.Ngo.Hitchin.PicardModificationProof

/-! # Component sheaves of the neutral and full Picard models -/

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.EtaleFamilyComponents

universe u v w d e

namespace Langlands.Ngo.Hitchin

/-- Recover a pointwise presentation from the prescribed dual image. -/
private theorem presents_of_dual_image {B : Scheme.{u}} {A : Over B}
    {N : Type u} [AddCommGroup N] {G : Type d} [Group G]
    {K : Type e} [Field K] [IsAlgClosed K] [CharZero K]
    {p : A.left → Subgroup G × Subgroup G} {F : Geometric A.left → AddCommGrpCat.{u+1}}
    {q : GeometricComponentMaps F N}
    {L : Subgroup G × Subgroup G → Set (Multiplicative N →* Kˣ)}
    (h : HasDualImage (A := A) p q L) (R : Subgroup G × Subgroup G → AddSubgroup N)
    (hR : ∀ Q, R Q = cocharacterAnnihilator (L Q)) :
    PresentsGeometricComponents q (R ∘ p) := by
  intro t
  refine ⟨(h t).1, ?_⟩
  exact ((cocharacterRelations.{d, u, e, u+1} N K).1 _ (q t)).symm.trans
    ((congrArg cocharacterAnnihilator (h t).2).trans (hR _).symm)

/-- The interpolating square realizes the component quotient for any model
whose centralizer embeds as an open subgroup of an affine group. -/
private theorem describedBy_of_interpolation
    {B : Scheme.{u}} {X A : Over B} {T C P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}
    {a : Parameter X C A} {x : A ⟶ X} {b : A.left ⟶ T.left} {w : A.left ⟶ P.left}
    {I : Type v} {M : Type w} [AddCommGroup M] {N : Type u} [AddCommGroup N]
    {R : RootDatum I M N} {J : CommGroupScheme C.left} [Smooth J.X.hom]
    (D : PicardModel X rs π P a x b w R J)
    (H : GroupScheme (family X A).left) [IsAffineHom H.X.hom]
    (i : (centralizer X J a).toGrp ⟶ H) [IsOpenImmersion i.hom.hom.left]
    (hi : InterpolatesByCocharacters X a x b w R D.chart D.affine D.q)
    {G : Type d} [Group G] {ρ : Representation ℤ G N} {p : A.left → Subgroup G × Subgroup G}
    {L : Subgroup G × Subgroup G → AddSubgroup N}
    (hq : PresentsGeometricComponents D.q (L ∘ p)) (hs : ComponentQuotientOnStrata ρ p L) :
    D.DescribedBy ρ p L := by
  obtain ⟨E, g, _, hg⟩ := hi
  obtain ⟨ht, hr⟩ := picardModification B X A C J a D.affine H i N D.q E.Q g hg
  have := D.connected
  refine ⟨?_, hq, hr x D.rigidified (L ∘ p) hs.1 hq, hs⟩
  intro ν
  obtain ⟨F, _, hF⟩ := ht ν
  exact ⟨F, hF⟩

/-- The two Picard models on the pointed parameter scheme and the unique
comparison of their component sheaves respecting cocharacters. -/
theorem pointedPicardSheaves : PointedPicardSheavesStatement.{u, v, w, d, e} := by
  intro k _ X _ _ A T C π rs _ P _ a x r hr S c z b w J J' _ _ _ ι hι
    I M _ N _ _ _ R D D' S' G _ _ ρ K _ _ _ W₀ F hF p hd' hd
  obtain ⟨hs', hs, hep⟩ := componentSheaves S.left S' G N ρ K W₀ F hF
  obtain ⟨_, _, _, _, hrel⟩ := (cocharacterRelations.{d, u, e, u+1} N K).2 G ρ W₀
  have hq' := presents_of_dual_image hd' (neutralRelations ρ) (fun Q => (hrel Q).1)
  have hq := presents_of_dual_image hd (componentRelations ρ W₀) (fun _ => rfl)
  let H : GroupScheme (family X S).left := (centralizer X J c).toGrp
  have : IsAffineHom H.X.hom := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback J.X.hom c.left) inferInstance
  let i : (centralizer X J' c).toGrp ⟶ H := (GroupScheme.baseChange c.left).map ι
  have : IsOpenImmersion i.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) c.left ι.hom.hom hι.isOpenImmersion
  let j : H ⟶ H := 𝟙 H
  have : IsOpenImmersion j.hom.hom.left := inferInstanceAs (IsOpenImmersion (𝟙 H.X.left))
  have interp := cocharacterInterpolation.{u, v, w} k X A T C π rs P a x r hr
  refine ⟨describedBy_of_interpolation D' H i ?_ hq' hs',
    describedBy_of_interpolation D H j ?_ hq hs, hep⟩
  · exact interp J' I M N R D'.chart D'.affine D'.q D'.modification
  · exact interp J I M N R D.chart D.affine D.q D.modification

end Langlands.Ngo.Hitchin
