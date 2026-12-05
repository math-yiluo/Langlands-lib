/-
The proof of `isZero_sheaf_ab_of_forall_exists` is adapted from the proof of
`CategoryTheory.GrothendieckTopology.isZero_sheaf_iff_of_forall_exists` in weil-conjectures,
`WeilConjectures/CategoryTheory/Sites/WeaklyContractible.lean`, and the proof of
`subsingleton_openImmersionLowerShriek_ab_of_forall_exists_retraction` is adapted from the proof of
`AlgebraicGeometry.ProEtale.subsingleton_openImmersionLowerShriek_closedLiftSpec` in
weil-conjectures, `WeilConjectures/SixFunctors/ProEtale/OpenClosed/ClosedLiftSections.lean`, both
at commit a25955cde4f85f67bef3149a6efc3efe20c22132, Copyright (c) 2026 Claude, released under the
Apache 2.0 license (`licenses/WeilConjectures/LICENSE`). Modified in Langlands-lib,
5 December 2026: the first proof is restricted to abelian sheaves in place of sheaves of modules,
and to the implication from vanishing sections to vanishing of the sheaf; the second is
generalized from the henselian lift `Spec H_A(C̄)` over `Spec A` to an arbitrary object
`W ≅ Spec R` of `X_proét` with an explicit retraction hypothesis and the hypothesis that every
nonempty open and closed subset of `W` has a point outside the image of `j`, and is stated for
abelian sheaves in place of sheaves of modules.
-/
import WeilConjectures.SixFunctors.ProEtale.OpenClosed.ClosedLiftSections
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.WeaklyContractibleSections

/-!
# Detection on weakly contractible objects and sections of extensions by zero

Three facts about the small pro-étale site of a scheme, for abelian sheaves and for module objects
over a condensed coefficient ring `Λ`:

* `isZero_sheaf_ab_of_forall_exists`: if every object of a site is covered by objects satisfying
  `P`, an abelian sheaf whose sections over all objects satisfying `P` vanish is zero;
* `acyclic_of_forall_sectionsFunctor`: if moreover the objects satisfying `P` are weakly
  contractible, a complex of module objects over `Λ` is acyclic as soon as its complexes of
  sections over all objects satisfying `P` are acyclic;
* `subsingleton_openImmersionLowerShriek_ab_of_forall_exists_retraction`: the extension by zero
  `j_! N` of an abelian sheaf along an open immersion `j : U ⟶ X` has no nonzero section over an
  object `W ≅ Spec R` of `X_proét` such that every faithfully flat ind-étale `R`-algebra has a
  retraction and every nonempty open and closed subset of `W` contains a point not over `U`.
-/

noncomputable section

universe v u w w'

open CategoryTheory Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open scoped CategoryTheory.Obj

namespace Langlands.AlgebraicGeometry

section Detection

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (P : C → Prop)

/-- If every object of the site is covered by objects satisfying `P`, an abelian sheaf whose
sections over every object satisfying `P` vanish is zero. -/
theorem isZero_sheaf_ab_of_forall_exists [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    (hP : ∀ V : C, ∃ (ι : Type w') (W : ι → C) (f : ∀ i, W i ⟶ V),
      (∀ i, P (W i)) ∧ Sieve.ofArrows W f ∈ J V)
    (F : Sheaf J AddCommGrpCat.{w}) (h : ∀ W, P W → Subsingleton (F.obj.obj (op W))) :
    IsZero F := by
  refine Sheaf.isZero_of_isZero_obj F fun V ↦ ?_
  obtain ⟨ι, W, f, hW, hcov⟩ := hP V.unop
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun x y ↦ ?_⟩
  refine Sheaf.isSeparated F V.unop _ hcov x y ?_
  rintro Z g ⟨_, a, _, ⟨i⟩, rfl⟩
  have := h _ (hW i)
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Subsingleton.elim (F.obj.map (f i).op x) (F.obj.map (f i).op y)]

end Detection

section Acyclic

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] {X : Scheme.{u}}

/-- A complex of module objects over `Λ` on `X_proét` is acyclic if its complexes of sections over
the objects satisfying `P` are acyclic, provided that the objects satisfying `P` are weakly
contractible and every object is covered by them. Sections over a weakly contractible object
compute the homology objects, and these vanish by `isZero_sheaf_ab_of_forall_exists`. -/
theorem acyclic_of_forall_sectionsFunctor (P : X.ProEt → Prop)
    (hP : ∀ V : X.ProEt, ∃ (ι : Type u) (W : ι → X.ProEt) (f : ∀ i, W i ⟶ V),
      (∀ i, P (W i)) ∧ Sieve.ofArrows W f ∈ Scheme.ProEt.topology X V)
    (hPW : ∀ W, P W → (Scheme.ProEt.topology X).IsWeaklyContractible.{u + 1} W)
    (K : CochainComplex (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)) ℤ)
    (hK : ∀ W, P W →
      (((sectionsFunctor Λ W).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic) :
    K.Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff, ShortComplex.exact_iff_isZero_homology]
  have hH : IsZero ((CategoryTheory.Mod.forget _).obj (K.sc n).homology) := by
    refine isZero_sheaf_ab_of_forall_exists.{u, u + 1, u + 1, u} P hP _ fun W hW ↦ ?_
    have := preservesHomology_sectionsFunctor Λ (hPW W hW)
    have h₁ : ((K.sc n).map (sectionsFunctor Λ W)).Exact := hK W hW n
    exact AddCommGrpCat.subsingleton_of_isZero
      (((ShortComplex.exact_iff_isZero_homology _).1 h₁).of_iso
        ((K.sc n).mapHomologyIso (sectionsFunctor Λ W)).symm)
  exact ⟨fun Y ↦ ⟨⟨⟨0⟩, fun f ↦
      (CategoryTheory.Mod.forget _).map_injective (hH.eq_of_src _ _)⟩⟩,
    fun Y ↦ ⟨⟨⟨0⟩, fun f ↦
      (CategoryTheory.Mod.forget _).map_injective (hH.eq_of_tgt _ _)⟩⟩⟩

end Acyclic

section LowerShriek

variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- **Extension by zero has no sections over contractible pieces away from `U`.** Let
`W ≅ Spec R` be an object of `X_proét` such that every faithfully flat ind-étale `R`-algebra has a
retraction, and every nonempty open and closed subset of `W` contains a point whose image in `X`
is not in the image of the open immersion `j : U ⟶ X`. Then the extension by zero `j_! N` of an
abelian sheaf `N` on `U_proét` has no nonzero section over `W`. Every covering of `W` is refined
by a decomposition of `W` into pairwise disjoint open pieces; each nonempty piece is open and
closed, so it does not map to `U`, and the presheaf extension by zero vanishes on it. -/
theorem subsingleton_openImmersionLowerShriek_ab_of_forall_exists_retraction {W : X.ProEt}
    {R : CommRingCat.{u}}
    (hR : ∀ (T : Type u) [CommRing T] [Algebra R T] [Algebra.IndEtale R T]
      [Module.FaithfullyFlat R T], ∃ f : T →+* R, f.comp (algebraMap R T) = RingHom.id R)
    (e : W.left ≅ Spec R)
    (hcl : ∀ s : Set W.left, IsClopen s → s.Nonempty →
      ∃ x ∈ s, W.hom.base x ∉ Set.range j.base)
    (N : Sheaf (Scheme.ProEt.topology U) Ab.{u + 1}) :
    Subsingleton (((j)_!open[Ab.{u + 1}].obj N).obj.obj (op W)) := by
  have : MorphismProperty.IsStableUnderComposition
      (@_root_.AlgebraicGeometry.WeaklyEtale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  let G : U.ProEt ⥤ X.ProEt :=
    MorphismProperty.Over.map (P := @_root_.AlgebraicGeometry.WeaklyEtale) ⊤
    (inferInstance : _root_.AlgebraicGeometry.WeaklyEtale j)
  let P := G.op.lan.obj N.obj
  let F : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1} :=
    (presheafToSheaf (Scheme.ProEt.topology X) _).obj P
  change Subsingleton (F.obj.obj (op W))
  suffices h0 : ∀ x : F.obj.obj (op W), x = 0 from
    ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
  intro x
  obtain ⟨κ, O, hdisj, hcov, hO⟩ :=
    Scheme.ProEt.exists_disjoint_opens_of_forall_exists_retraction hR e
      (Presheaf.imageSieve_mem (Scheme.ProEt.topology X)
        (toSheafify (Scheme.ProEt.topology X) P) x)
  have hloc : ∀ k, F.obj.map (Scheme.ProEt.ofOpenImmersionHom W (O k).ι).op x = 0 := by
    intro k
    obtain ⟨t, ht⟩ := hO k
    by_cases hk : (O k : Set W.left).Nonempty
    · -- the presheaf extension by zero vanishes on a piece not over `U`
      have hclopen : IsClopen (O k : Set W.left) := by
        refine ⟨⟨?_⟩, (O k).isOpen⟩
        have : (O k : Set W.left)ᶜ = ⋃ l ∈ {l | l ≠ k}, (O l : Set W.left) := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
          refine ⟨fun hx ↦ ?_, fun ⟨l, hl, hx⟩ hx' ↦
            (disjoint_iff.1 (hdisj l k hl)).le ⟨hx, hx'⟩⟩
          obtain ⟨l, hl⟩ := hcov x
          exact ⟨l, fun h ↦ hx (h ▸ hl), hl⟩
        rw [this]
        exact isOpen_biUnion fun l _ ↦ (O l).isOpen
      obtain ⟨z, hz, hzU⟩ := hcl _ hclopen hk
      have : IsEmpty (CostructuredArrow G.op
          (op (Scheme.ProEt.ofOpenImmersion W (O k).ι))) := by
        refine ⟨fun g ↦ ?_⟩
        obtain ⟨y, rfl⟩ : z ∈ Set.range (O k).ι.base := by rw [Scheme.Opens.range_ι]; exact hz
        have hw := MorphismProperty.Over.w g.hom.unop
        refine hzU ⟨(g.left.unop.hom.base (g.hom.unop.left.base y)), ?_⟩
        have := congrArg (fun φ ↦ φ.base y) hw
        simp only [Scheme.Hom.comp_base] at this
        exact this
      have hc := G.op.isPointwiseLeftKanExtensionLeftKanExtensionUnit N.obj
        (op (Scheme.ProEt.ofOpenImmersion W (O k).ι))
      have hz0 : IsZero (P.obj (op (Scheme.ProEt.ofOpenImmersion W (O k).ι))) := by
        rw [IsZero.iff_id_eq_zero]
        exact hc.hom_ext fun g ↦ isEmptyElim g
      rw [← ht, (AddCommGrpCat.subsingleton_of_isZero hz0).elim t 0, map_zero]
    · -- sections over the empty scheme vanish
      have : IsEmpty (Scheme.ProEt.ofOpenImmersion W (O k).ι).left := by
        refine ⟨fun y ↦ hk ⟨(O k).ι.base y, ?_⟩⟩
        rw [← Scheme.Opens.range_ι (O k)]
        exact ⟨y, rfl⟩
      have := Scheme.ProEt.isTerminalSectionsOfIsEmpty F
        (Scheme.ProEt.ofOpenImmersion W (O k).ι)
      exact (AddCommGrpCat.subsingleton_of_isZero this.isZero).elim _ _
  have hS : Sieve.ofArrows _ (fun k ↦ Scheme.ProEt.ofOpenImmersionHom W (O k).ι) ∈
      Scheme.ProEt.topology X W :=
    Scheme.ProEt.mem_topology_of_openImmersion _ (fun k ↦ (O k).ι)
      (fun x ↦ by obtain ⟨k, hk⟩ := hcov x; exact ⟨k, by rw [Scheme.Opens.range_ι]; exact hk⟩)
      (fun k ↦ Sieve.ofArrows_mk _ _ k)
  have hsh := (isSheaf_iff_isSheaf_of_type _ _).1
    (Presheaf.isSheaf_comp_of_isSheaf _ F.obj (forget AddCommGrpCat.{u + 1}) F.property) _ hS
  rw [← Presieve.isSheafFor_iff_generate] at hsh
  refine hsh.isSeparatedFor.ext fun Y g hg ↦ ?_
  rcases hg with ⟨k⟩
  change F.obj.map _ x = F.obj.map _ 0
  rw [hloc k, map_zero]

end LowerShriek

end Langlands.AlgebraicGeometry
