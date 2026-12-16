import Langlands.AbelianScheme.GeometricChevalleyInvariance
import Langlands.AbelianScheme.TateInjectiveSplitSemiabelian
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.GroupScheme.FppfHomDescent
import Langlands.GroupScheme.KernelSquareTransport
import Langlands.GroupScheme.Rational.FppfQuotientAction
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange

/-! # Uniqueness and field extension of the geometric Chevalley quotient -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

set_option maxHeartbeats 800000

namespace GeometricChevalley

open GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G H : CommGroupScheme (Spec (CommRingCat.of k))}
  {A B : AbelianScheme (Spec (CommRingCat.of k))}
  {q : G ⟶ A.toCommGroupScheme} {r : H ⟶ B.toCommGroupScheme}

/-- Every map to an abelian variety descends uniquely through the quotient. -/
theorem desc (hq : IsGeometricChevalleyQuotient G A q) (f : G.toGrp ⟶ B.toGrp) :
    ∃! d : A.toGrp ⟶ B.toGrp, CommGroupScheme.groupHom q ≫ d = f := by
  have hs : Smooth (CommGroupScheme.hom q) := hq.1
  have hu : Surjective (CommGroupScheme.hom q) := hq.2.1
  apply FppfHomDescent.existsUnique_hom
  have hk : Smooth (GroupScheme.kernel (CommGroupScheme.groupHom q)).X.hom := hq.2.2.1
  have ha : IsAffineHom (GroupScheme.kernel (CommGroupScheme.groupHom q)).X.hom := hq.2.2.2.1
  have hc : ConnectedSpace (GroupScheme.kernel (CommGroupScheme.groupHom q)).X.left := hq.2.2.2.2
  refine (eq_one_of_smooth_connected_affine_of_proper _).trans ?_
  apply GroupScheme.hom_ext_points
  intro Y x
  simp [Grp.zero_hom, Mon.zero_hom, ← Hom.one_def]

/-- Compatible comparison of quotients across an isomorphism of sources. -/
theorem comparison (hq : IsGeometricChevalleyQuotient G A q)
    (hr : IsGeometricChevalleyQuotient H B r) (e : G.toGrp ≅ H.toGrp) :
    ∃ d : A.toGrp ≅ B.toGrp,
      e.hom ≫ CommGroupScheme.groupHom r = CommGroupScheme.groupHom q ≫ d.hom := by
  obtain ⟨f, hf, -⟩ := desc (B := B) hq (e.hom ≫ CommGroupScheme.groupHom r)
  obtain ⟨g, hg, -⟩ := desc (B := A) hr (e.inv ≫ CommGroupScheme.groupHom q)
  refine ⟨⟨f, g, ?_, ?_⟩, hf.symm⟩
  · apply (desc (B := A) hq (CommGroupScheme.groupHom q)).unique
    · rw [← Category.assoc, hf, Category.assoc, hg, Iso.hom_inv_id_assoc]
    · exact Category.comp_id _
  · apply (desc (B := B) hr (CommGroupScheme.groupHom r)).unique
    · rw [← Category.assoc, hg, Category.assoc, hf, Iso.inv_hom_id_assoc]
    · exact Category.comp_id _

/-- Relative dimension is unchanged by a group isomorphism over the base. -/
theorem dimension_iso {S : Scheme.{u}} {X Y : GroupScheme S} (e : X ≅ Y) {d : ℕ}
    (h : SmoothOfRelativeDimension d Y.X.hom) : SmoothOfRelativeDimension d X.X.hom := by
  have : IsIso e.hom.hom.hom := (Grp.forget _).map_isIso e.hom
  have : IsIso e.hom.hom.hom.left := (Over.forget _).map_isIso e.hom.hom.hom
  rw [← Over.w e.hom.hom.hom]
  simpa only [zero_add] using
    (inferInstance : SmoothOfRelativeDimension (0 + d) (e.hom.hom.hom.left ≫ Y.X.hom))

/-- The kernel dimensions coincide for isomorphic sources. -/
theorem kernel_dimension_eq (hq : IsGeometricChevalleyQuotient G A q)
    (hr : IsGeometricChevalleyQuotient H B r) (e : G.toGrp ≅ H.toGrp) {δ ε : ℕ}
    (hδ : SmoothOfRelativeDimension δ (CommGroupScheme.kernel q).X.hom)
    (hε : SmoothOfRelativeDimension ε (CommGroupScheme.kernel r).X.hom) : δ = ε := by
  obtain ⟨d, hd⟩ := comparison hq hr e
  have : ConnectedSpace (CommGroupScheme.kernel q).X.left := hq.2.2.2.2
  exact RelativeRoot.relativeDimension_eq _ hδ (dimension_iso
    (kernelSquareIso (CommGroupScheme.groupHom q) (CommGroupScheme.groupHom r) e d hd) hε)

end GeometricChevalley

open GeometricChevalley

/-- A geometric Chevalley quotient is unique up to unique compatible isomorphism. -/
theorem chevalleyQuotientUniqueness : ChevalleyQuotientUniquenessStatement.{u} := by
  intro k _ _ G
  constructor
  · intro A B q r hq hr
    obtain ⟨d, hd⟩ := comparison hq hr (Iso.refl _)
    rw [Iso.refl_hom, Category.id_comp] at hd
    let e : A ≅ B := ⟨Additive.ofMul d.hom, Additive.ofMul d.inv,
      congrArg Additive.ofMul d.hom_inv_id, congrArg Additive.ofMul d.inv_hom_id⟩
    refine ⟨e, congrArg Additive.ofMul hd.symm, ?_⟩
    intro e' he'
    apply Iso.ext
    exact congrArg Additive.ofMul ((desc (B := B) hq (CommGroupScheme.groupHom r)).unique
      (y₁ := groupHom e'.hom) (y₂ := d.hom) (congrArg Additive.toMul he') hd.symm)
  · rintro δ ε ⟨A, q, hq, hδ⟩ ⟨B, r, hr, hε⟩
    exact kernel_dimension_eq hq hr (Iso.refl _) hδ hε

/-- A geometric Chevalley quotient stays such a quotient over a larger
algebraically closed field, with unchanged kernel dimension. -/
theorem chevalleyQuotientBaseChange : ChevalleyQuotientBaseChangeStatement.{u} := by
  intro k K _ _ _ _ b G
  suffices h : ∀ (A : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ A.toCommGroupScheme),
      IsGeometricChevalleyQuotient G A q →
        IsGeometricChevalleyQuotient ((CommGroupScheme.baseChange b).obj G)
          ((baseChange b).obj A) ((CommGroupScheme.baseChange b).map q) ∧
        ∀ δ : ℕ, SmoothOfRelativeDimension δ (CommGroupScheme.kernel q).X.hom →
          SmoothOfRelativeDimension δ
            (CommGroupScheme.kernel ((CommGroupScheme.baseChange b).map q)).X.hom by
    refine ⟨h, ?_⟩
    rintro δ ⟨A, q, hq, hδ⟩
    exact ⟨_, _, (h A q hq).1, (h A q hq).2 δ hδ⟩
  intro A q hq
  let J := GroupScheme.kernel (CommGroupScheme.groupHom q)
  let J' := GroupScheme.kernel ((GroupScheme.baseChange b).map (CommGroupScheme.groupHom q))
  let e : (GroupScheme.baseChange b).obj J ≅ J' :=
    GroupScheme.kernelBaseChangeIso b (CommGroupScheme.groupHom q)
  have hs : Smooth J.X.hom := hq.2.2.1
  have ha : IsAffineHom J.X.hom := hq.2.2.2.1
  have hc : ConnectedSpace J.X.left := hq.2.2.2.2
  have : GeometricallyConnected J.X.hom := GroupScheme.geometricallyConnected_of_connected J
  have : UniversallyOpen J.X.hom := UniversallyOpen.of_flat _
  have hc' : ConnectedSpace ((GroupScheme.baseChange b).obj J).X.left :=
    inferInstanceAs (ConnectedSpace (pullback J.X.hom b : Scheme.{u}))
  obtain ⟨hs', hc''⟩ := GroupScheme.smooth_connected_of_groupIso e.symm
    (inferInstanceAs (Smooth (pullback.snd J.X.hom b))) hc'
  have ha' : IsAffineHom J'.X.hom := by
    have : IsIso e.inv.hom.hom := (Grp.forget _).map_isIso e.inv
    have : IsIso e.inv.hom.hom.left := (Over.forget _).map_isIso e.inv.hom.hom
    rw [← Over.w e.inv.hom.hom]
    have : IsAffineHom ((GroupScheme.baseChange b).obj J).X.hom :=
      inferInstanceAs (IsAffineHom (pullback.snd J.X.hom b))
    infer_instance
  have hpb := (GroupScheme.RelativeIdentityComponent.overPullback_isPullback b
    (CommGroupScheme.groupHom q).hom.hom).flip
  refine ⟨⟨MorphismProperty.of_isPullback (P := @Smooth) hpb hq.1,
    MorphismProperty.of_isPullback (P := @Surjective) hpb hq.2.1, hs', ha', hc''⟩, ?_⟩
  intro δ hδ
  have : SmoothOfRelativeDimension δ J.X.hom := hδ
  exact dimension_iso e.symm (inferInstanceAs (SmoothOfRelativeDimension δ (pullback.snd J.X.hom b)))

/-- Uniqueness and scalar-extension invariance of the geometric Chevalley quotient. -/
theorem chevalleyQuotientInvariance : ChevalleyQuotientInvarianceStatement.{u} :=
  ⟨chevalleyQuotientUniqueness, chevalleyQuotientBaseChange⟩

end Langlands.AbelianScheme
