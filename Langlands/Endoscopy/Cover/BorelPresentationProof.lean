import Langlands.Endoscopy.Cover.BorelPresentation
import Langlands.Endoscopy.Cover.QuasiSplitProof
import Langlands.GroupScheme.Reductive.StarActionQuasiSplitProof
import Langlands.GroupScheme.AffinePointClosedImmersion
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # The topologically exact presentation from a Borel pair -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme _root_.Topology
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj SemidirectProduct

universe u v

namespace BorelPresentation
open SemidirectProduct

variable {C T U G : Type*} [Group C] [CommGroup T] [Group U] [Group G]
  [TopologicalSpace C] [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace G]
  [IsTopologicalGroup C] [IsTopologicalGroup T] [IsTopologicalGroup G]
  (α : T →* MulAut C)

/-- The product topology works for any jointly continuous action. -/
theorem topologicalGroup (ha : Continuous (fun p : T × C => α p.1 p.2)) :
    IsTopologicalGroup (C ⋊[α] T) where
  continuous_mul := by
    change Continuous ((homeomorphProd α).symm ∘ fun p : (C ⋊[α] T) × (C ⋊[α] T) =>
      (p.1.left * α p.1.right p.2.left, p.1.right * p.2.right))
    refine (homeomorphProd α).symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact ((continuous_left α).comp continuous_fst).mul
        (ha.comp (((continuous_right α).comp continuous_fst).prodMk
          ((continuous_left α).comp continuous_snd)))
    · exact ((continuous_right α).comp continuous_fst).mul
        ((continuous_right α).comp continuous_snd)
  continuous_inv := by
    change Continuous ((homeomorphProd α).symm ∘ fun p : C ⋊[α] T =>
      (α p.right⁻¹ p.left⁻¹, p.right⁻¹))
    exact (homeomorphProd α).symm.continuous.comp
      ((ha.comp ((continuous_right α).inv.prodMk (continuous_left α).inv)).prodMk
        (continuous_right α).inv)

/-- The kernel of projection to the acting group is the original group. -/
def leftEquiv : C ≃ₜ* (rightHom (φ := α)).ker where
  toFun c := ⟨inl c, rfl⟩
  invFun x := x.val.left
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    exact SemidirectProduct.ext rfl (show x.val.right = 1 from x.property).symm
  map_mul' c c' := Subtype.ext (map_mul inl c c')
  continuous_toFun := by
    have hc : Continuous (fun c : C => (inl c : C ⋊[α] T)) :=
      (homeomorphProd α).symm.continuous.comp (continuous_id.prodMk continuous_const)
    exact hc.subtype_mk _
  continuous_invFun := (continuous_left α).comp continuous_subtype_val

variable [LocallyCompactSpace C] [LocallyCompactSpace T] [LocallyCompactSpace G]
  [T2Space C] [T2Space T] [T2Space G] [SecondCountableTopology C] [SecondCountableTopology T]
  (i : U →* C) (d : U →* T) (p : C →* G) (j : T →* G)

/-- Exactness, centrality and the topology for a pullback with rational factorization. -/
theorem present (hi : IsEmbedding i) (hd : Continuous d) (hp : Continuous p) (hj : Continuous j)
    (hcom : ∀ u, p (i u) = j (d u))
    (hpull : ∀ c t, p c = j t → ∃ u, i u = c ∧ d u = t)
    (hs : ∀ g, ∃ c t, p c * j t = g)
    (ha : Continuous (fun z : T × C => α z.1 z.2))
    (hact : ∀ t c, p (α t c) = MulAut.conj (j t) (p c))
    (hfix : ∀ t u, α t (i u) = i u) (hinn : ∀ u, α (d u) = MulAut.conj (i u)) :
    IsTopologicalGroup (C ⋊[α] T) ∧ T2Space (C ⋊[α] T) ∧ LocallyCompactSpace (C ⋊[α] T) ∧
    ∃ (P : TorusPresentation U (C ⋊[α] T) G T) (e : C ≃ₜ* P.torus.ker),
      TopologicalGroup.IsSES P.row.inl P.row.rightHom ∧
      Continuous P.torus ∧ Continuous P.sectionHom ∧ P.torusMap = d ∧
      (∀ u, e (i u) = P.scTorus u) ∧ P.torus = rightHom ∧ P.sectionHom = inr ∧
      (∀ c, (e c).val = inl c) ∧ (∀ u, P.row.inl u = ⟨i u, (d u)⁻¹⟩) ∧
      (∀ x, P.row.rightHom x = p x.left * j x.right) := by
  have ht := topologicalGroup α ha
  have : SecondCountableTopology (C ⋊[α] T) := (homeomorphProd α).secondCountableTopology
  let r : (C ⋊[α] T) →* G := SemidirectProduct.lift p j (fun t => MonoidHom.ext (hact t))
  let l : U →* (C ⋊[α] T) := {
    toFun u := ⟨i u, (d u)⁻¹⟩
    map_one' := by ext <;> simp
    map_mul' u v := by ext <;> simp [-map_inv, hfix, mul_comm] }
  have hr : Continuous r := (hp.comp (continuous_left α)).mul (hj.comp (continuous_right α))
  have hl : Continuous l := (homeomorphProd α).symm.continuous.comp (hi.continuous.prodMk hd.inv)
  have he : IsEmbedding l := IsEmbedding.of_comp hl (continuous_left α) hi
  have hs' : Function.Surjective r := by
    intro g
    obtain ⟨c,t,h⟩ := hs g
    exact ⟨⟨c,t⟩,h⟩
  have hk : l.range = r.ker := by
    apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      change p (i u) * j (d u)⁻¹ = 1
      rw [map_inv,hcom,mul_inv_cancel]
    · intro x hx
      change p x.left * j x.right = 1 at hx
      obtain ⟨u,hu,hv⟩ := hpull x.left x.right⁻¹ (by rw [map_inv]; exact eq_inv_of_mul_eq_one_left hx)
      exact ⟨u,SemidirectProduct.ext hu (by change (d u)⁻¹ = _; rw [hv,inv_inv])⟩
  have hcen : l.range ≤ Subgroup.center (C ⋊[α] T) := by
    rintro _ ⟨u,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply SemidirectProduct.ext
    · change x.left * α x.right (i u) = i u * α (d u)⁻¹ x.left
      rw [hfix,map_inv,hinn,← map_inv,MulAut.conj_apply,inv_inv,mul_assoc (i u)⁻¹,mul_inv_cancel_left]
    · exact mul_comm _ _
  let P : TorusPresentation U (C ⋊[α] T) G T := {
    row := ⟨l,r,he.injective,hk,hs'⟩
    central := hcen
    torus := rightHom
    sectionHom := inr
    rightInverse := rfl }
  have hd' : P.torusMap = d := MonoidHom.ext (fun u => inv_inv (d u))
  refine ⟨ht,inferInstance,inferInstance,P,leftEquiv α,?_,continuous_right α,?_,hd',?_,
    rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · have hc : IsClosed (Set.range l) := by
      change IsClosed (l.range : Set (C ⋊[α] T))
      rw [hk]
      exact isClosed_eq hr continuous_const
    exact ⟨⟨he,hc⟩,⟨hs',hr,r.isOpenMap_of_sigmaCompact hs' hr⟩,MonoidHom.mulExact_iff.mpr hk.symm⟩
  · exact (homeomorphProd α).symm.continuous.comp (continuous_const.prodMk continuous_id)
  · intro u
    apply Subtype.ext
    change inl (i u) = l u * inr (P.torusMap u)
    rw [hd']
    ext <;> simp [l]

end BorelPresentation

variable (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Use the rational Borel for the torus and the derived cover of any choice. -/
theorem exists_admissibleChoice (h : IsQuasiSplit G) :
    ∃ a : Choice F G, IsAdmissibleChoice F G a := by
  obtain ⟨B,b,hb⟩ := h.exists_isGeometricBorelSubgroup
  obtain ⟨T,t,ht⟩ := StarActionQuasiSplit.exists_isMaximalTorus_comp_of_isGeometricBorel
    h.isConnectedReductive hb
  let a := chosenChoice F G h.isConnectedReductive
  exact ⟨⟨T,t ≫ b,ht,a.derived,a.cover,a.derivedInclusion,a.covering,a.isCover⟩,B,b,t,hb,rfl⟩

/-- The defining pullback of the full preimage torus, evaluated on points. -/
theorem scTorusPoints_pullback (a : Choice F G) :
    (∀ u, derivedPointsMap F G a (scTorusPointsMap F G a u) =
      maximalInclusion F G a (scPointsMap F G a u)) ∧
    ∀ c t, derivedPointsMap F G a c = maximalInclusion F G a t →
      ∃ u, scTorusPointsMap F G a u = c ∧ scPointsMap F G a u = t := by
  have h := subgroupIntersection_isPullback (a.covering ≫ a.derivedInclusion) a.inclusion
  constructor
  · intro u
    change (u ≫ a.scInclusion.hom.hom) ≫ (a.covering ≫ a.derivedInclusion).hom.hom =
      (u ≫ (subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion).hom.hom) ≫
        a.inclusion.hom.hom
    rw [Category.assoc, Category.assoc, h.w]
  · intro c t he
    exact ⟨h.lift c t he, h.lift_fst c t he, h.lift_snd c t he⟩

/-- The presentation and both covers for a quasi-split group with a specified
conjugation action and rational factorization. -/
theorem borelPresentation : BorelPresentationStatement.{u,v} := by
  intro k _ _ _ _ _ _ M h
  refine ⟨exists_admissibleChoice k M h,?_⟩
  intro b hb hs α ha H
  let : TopologicalSpace (CommAlgCat.of k k) := inferInstanceAs (TopologicalSpace k)
  let : IsTopologicalRing (CommAlgCat.of k k) := inferInstanceAs (IsTopologicalRing k)
  let : T2Space (CommAlgCat.of k k) := inferInstanceAs (T2Space k)
  let : LocallyCompactSpace (CommAlgCat.of k k) := inferInstanceAs (LocallyCompactSpace k)
  let : SecondCountableTopology (CommAlgCat.of k k) := inferInstanceAs (SecondCountableTopology k)
  have hR := b.isMaximal.1.isConnectedReductive_of_fieldSplitting
  have := hR.smooth
  have := hR.isAffineHom
  have : IsAffine b.torus.toGrp.X.left := isAffine_of_isAffineHom b.torus.toGrp.X.hom
  have : IsTopologicalGroup (TorusPoints k b.torus) :=
    GroupScheme.affinePointsIsTopologicalGroup b.torus.toGrp (CommAlgCat.of k k)
  have : T2Space (TorusPoints k b.torus) :=
    GroupScheme.affinePointsT2Space b.torus.toGrp (CommAlgCat.of k k)
  have : LocallyCompactSpace (TorusPoints k b.torus) :=
    GroupScheme.affinePointsLocallyCompactSpace b.torus.toGrp (CommAlgCat.of k k)
  have : SecondCountableTopology (TorusPoints k b.torus) :=
    GroupScheme.affinePointsSecondCountableTopology b.torus.toGrp (CommAlgCat.of k k)
  have hC := b.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hC.smooth
  have := hC.isAffineHom
  have : IsAffine b.cover.X.left := isAffine_of_isAffineHom b.cover.X.hom
  have : IsTopologicalGroup (ReductivePoints k b.cover) :=
    GroupScheme.affinePointsIsTopologicalGroup b.cover (CommAlgCat.of k k)
  have : T2Space (ReductivePoints k b.cover) :=
    GroupScheme.affinePointsT2Space b.cover (CommAlgCat.of k k)
  have : LocallyCompactSpace (ReductivePoints k b.cover) :=
    GroupScheme.affinePointsLocallyCompactSpace b.cover (CommAlgCat.of k k)
  have : SecondCountableTopology (ReductivePoints k b.cover) :=
    GroupScheme.affinePointsSecondCountableTopology b.cover (CommAlgCat.of k k)
  have := h.isConnectedReductive.smooth
  have := h.isConnectedReductive.isAffineHom
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have : IsTopologicalGroup (ReductivePoints k M) :=
    GroupScheme.affinePointsIsTopologicalGroup M (CommAlgCat.of k k)
  have : T2Space (ReductivePoints k M) :=
    GroupScheme.affinePointsT2Space M (CommAlgCat.of k k)
  have : LocallyCompactSpace (ReductivePoints k M) :=
    GroupScheme.affinePointsLocallyCompactSpace M (CommAlgCat.of k k)
  have : IsAffineHom b.scTorus.toGrp.X.hom := b.scPreimage_isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine b.scTorus.toGrp.X.left := isAffine_of_isAffineHom b.scTorus.toGrp.X.hom
  have : IsClosedImmersion b.scInclusion.hom.hom.left :=
    isClosedSubgroup_subgroupIntersectionFst (b.covering ≫ b.derivedInclusion) b.isMaximal.2.1
  have hi : IsEmbedding (scTorusPointsMap k M b) :=
    GroupScheme.isEmbedding_affinePointsTarget b.scTorus.toGrp b.cover (CommAlgCat.of k k) b.scInclusion
  have hd : Continuous (scPointsMap k M b) := GroupScheme.continuous_affinePointsTarget
    b.scTorus.toGrp (CommAlgCat.of k k) (CommGroupScheme.groupHom b.scToTorus)
  have hp : Continuous (derivedPointsMap k M b) := GroupScheme.continuous_affinePointsTarget
    b.cover (CommAlgCat.of k k) (b.covering ≫ b.derivedInclusion)
  have hj : Continuous (maximalInclusion k M b) := GroupScheme.continuous_affinePointsTarget
    b.torus.toGrp (CommAlgCat.of k k) b.inclusion
  obtain ⟨hw,hpull⟩ := scTorusPoints_pullback k M b
  obtain ⟨ht,h₂,hl,P,e,he,htor,hsec,hmap,hu,hpr,hsn,hc,hin,hr⟩ :=
    BorelPresentation.present α _ _ _ _ hi hd hp hj hw hpull hs ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  have hP : IsAdmissiblePresentation k M b P e := by
    refine ⟨hb,he,htor,hsec,hmap.symm ▸ hd,hmap,?_,?_,hu⟩
    · intro t
      rw [hsn,hr,SemidirectProduct.left_inr,SemidirectProduct.right_inr,map_one,one_mul]
      rfl
    · intro c
      rw [hc,hr,SemidirectProduct.left_inl,SemidirectProduct.right_inl,map_one,mul_one]
  refine ⟨ht,h₂,hl,P,e,hP,hpr,hsn,hc,hin,hr,?_⟩
  intro K _ _ _
  exact (quasiSplit.{u,v,u} k K M h b).2 H P e hP

end Langlands.Endoscopy.Cover
