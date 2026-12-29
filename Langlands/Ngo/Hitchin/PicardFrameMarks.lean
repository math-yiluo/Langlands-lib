import Langlands.Ngo.Hitchin.GenericTorusSection
import Langlands.Ngo.Hitchin.GeometricPuncture
import WeilConjectures.Mathlib.Topology.KrullDimension

/-! # Common finite marks for geometric Picard frames -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.Ngo.FamilyDisc
open Langlands.AlgebraicGeometry
open scoped Classical

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

section
variable {Y : Scheme.{u}} [IsIntegral Y] {Z : Over Y} [LocallyOfFiniteType Z.hom]
  (w : Over.mk (Y.fromSpecStalk (genericPoint Y)) ⟶ Z)
  {A : Over Y} (h : Set.range A.hom ⊆ (spreadFrame w).domain)

/-- Restrict a spread generic section to a test lying inside its domain. -/
def spreadAt : A ⟶ Z := by
  have hs : Set.range A.hom ⊆ Set.range (spreadFrame w).domain.ι := by
    rw [Scheme.Opens.range_ι]
    exact h
  exact Over.homMk (IsOpenImmersion.lift (spreadFrame w).domain.ι A.hom hs ≫
    (spreadFrame w).hom) (by rw [Category.assoc, spreadFrame_over, IsOpenImmersion.lift_fac])

theorem spreadAt_generic (i : Over.mk (Y.fromSpecStalk (genericPoint Y)) ⟶ A) :
    i ≫ spreadAt w h = w := by
  apply Over.OverMorphism.ext
  have hy : genericPoint Y ∈ (spreadFrame w).domain :=
    (genericPoint_specializes _).mem_open (spreadFrame w).domain.2
      (spreadFrame w).dense_domain.nonempty.choose_spec
  let j := (spreadFrame w).domain.fromSpecStalkOfMem (genericPoint Y) hy
  have he : j ≫ (spreadFrame w).hom = w.left := spreadFrame_generic w
  rw [Over.comp_left, ← he]
  unfold spreadAt
  simp only [Over.homMk_left, ← Category.assoc]
  congr 1
  apply (cancel_mono (spreadFrame w).domain.ι).mp
  rw [Category.assoc, IsOpenImmersion.lift_fac, Over.w]
  exact (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _).symm
end

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]

local notation "R₀" => CommAlgCat.of k k
local notation "Y₀" => curve X R₀
local notation "f₀" => Over.hom (family X (test R₀))

private local instance selfTestIso : IsIso f₀ := by
  have : IsIso (test R₀).hom := by
    change IsIso (Spec.map (𝟙 (CommRingCat.of k)))
    infer_instance
  exact inferInstanceAs (IsIso (pullback.snd (test R₀).hom X.hom))

private local instance selfTestIntegral : IsIntegral (Y₀) :=
  IsIntegral.of_isIso (inv f₀)

/-- Any nonempty open on the self-test contains the complement of a finite
set of marks. The initial closed marks can be retained. -/
theorem exists_marks_inside [NoetherianSpace X.left] (U : Set (Y₀))
    (hu : IsOpen U) (hne : U.Nonempty)
    (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) :
    ∃ t : Finset X.left, s ⊆ t ∧ (∀ x : t, IsClosed ({x.val} : Set X.left)) ∧
      ∀ (r : Finset X.left) (hr : ∀ x : r, IsClosed ({x.val} : Set X.left)),
      t ⊆ r → Set.range (away X R₀ r hr).hom ⊆ U := by
  let V := (inv f₀) ⁻¹' U
  have ho : IsOpen V := hu.preimage (inv f₀).continuous
  have hv : V.Nonempty := hne.preimage (inv f₀).surjective
  have hd : topologicalKrullDim X.left ≤ 1 :=
    (by simpa using (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 X.hom).le)
  let F := ho.finite_compl_of_topologicalKrullDim_le_one hd hv
  refine ⟨s ∪ F.toFinset, Finset.subset_union_left, ?_, ?_⟩
  · intro x
    rcases Finset.mem_union.mp x.property with hx | hx
    · exact hs ⟨x.val, hx⟩
    · exact ho.isClosed_singleton_of_mem_compl hd hv (F.mem_toFinset.mp hx)
  · intro r hr hsr y hy
    change y ∈ Set.range ((f₀) ⁻¹ᵁ (marks X r hr).compl).ι at hy
    rw [Scheme.Opens.range_ι] at hy
    have hnot : (f₀) y ∉ r := hy
    have hh : (f₀) y ∈ V := by
      by_contra he
      exact hnot (hsr (Finset.mem_union_right _ (F.mem_toFinset.mpr he)))
    change (inv f₀) ((f₀) y) ∈ U at hh
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at hh
    exact hh

variable [IsAlgClosed k] {C T : Over X.left} (a : Parameter X C (test (CommAlgCat.of k k)))
  {J : CommGroupScheme C.left} {rs : C.left.Opens} {π : T ⟶ C} {P : Over X.left}
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Surjective (π.left ∣_ rs)] [Surjective P.hom] (H : RegularTorusChart rs π P J M)
  (ha : (a.left ⁻¹' (rs : Set C.left)).Nonempty)

/-- A Picard frame over the function field at a generically regular parameter. -/
def picardGenericFrame (B : Picard X J a) :
    Over.mk ((Y₀).fromSpecStalk (genericPoint (Y₀))) ⟶ B.X := by
  let b : Spec (Y₀).functionField ⟶ Y₀ := (Y₀).fromSpecStalk (genericPoint (Y₀))
  have hb : Set.range (b ≫ a.left) ⊆ rs := by
    rintro _ ⟨x, rfl⟩
    have hx : b x ∈ Set.range ((Y₀).fromSpecStalk (genericPoint (Y₀))) := ⟨x, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hx
    change b x ⤳ genericPoint (Y₀) at hx
    exact (hx.trans (genericPoint_specializes ha.choose)).mem_open
      (rs.isOpen.preimage a.left.continuous) ha.choose_spec
  have ht : IsTorus ((baseChange b).obj (centralizer X J a).toGrp) :=
    IsTorus.of_iso (Descent.pullbackComparison a.left b _ rfl J.toGrp)
      (H.isTorusAt (K := (Y₀).functionField) _ hb)
  have : SmoothOfRelativeDimension 1 (f₀ ≫ X.hom) := by
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) (f₀ ≫ X.hom))
  exact genericFrame (f₀ ≫ X.hom) ht B

include H ha in
theorem exists_picard_marks [NoetherianSpace X.left] {I : Type v} [Finite I]
    (B : I → Picard X J a) (s : Finset X.left)
    (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) :
    ∃ t : Finset X.left, s ⊆ t ∧ (∀ x : t, IsClosed ({x.val} : Set X.left)) ∧
      ∀ (r : Finset X.left) (hr : ∀ x : r, IsClosed ({x.val} : Set X.left)), t ⊆ r →
        Set.range ((away X R₀ r hr).hom ≫ a.left) ⊆ rs ∧
        ∀ i, Nonempty (away X R₀ r hr ⟶ (B i).X) := by
  let w := fun i => picardGenericFrame X a H ha (B i)
  let U := a.left ⁻¹' (rs : Set C.left) ∩ ⋂ i, ((spreadFrame (w i)).domain : Set (Y₀))
  have ho : IsOpen U := (rs.isOpen.preimage a.left.continuous).inter
    (isOpen_iInter_of_finite fun i => (spreadFrame (w i)).domain.isOpen)
  have hn : U.Nonempty := by
    refine ⟨genericPoint (Y₀), (genericPoint_specializes ha.choose).mem_open
      (rs.isOpen.preimage a.left.continuous) ha.choose_spec, Set.mem_iInter.mpr ?_⟩
    intro i
    exact (genericPoint_specializes _).mem_open (spreadFrame (w i)).domain.isOpen
      (spreadFrame (w i)).dense_domain.nonempty.choose_spec
  obtain ⟨t, hst, ht, he⟩ := exists_marks_inside X U ho hn s hs
  refine ⟨t, hst, ht, fun r hr htr => ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact (he r hr htr ⟨x, rfl⟩).1
  · intro i
    exact ⟨spreadAt (w i) fun _ hy => Set.mem_iInter.mp (he r hr htr hy).2 i⟩

end Langlands.Ngo.Hitchin.DiscProduct
