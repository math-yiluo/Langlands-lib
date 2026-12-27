import Langlands.Endoscopy.Rigid.ReductiveCocenter
import Langlands.Endoscopy.Rigid.Reductive.PullLattice
import Langlands.Endoscopy.Rigid.TorusObjectMultiple
import Langlands.Endoscopy.Rigid.LiftLevel

/-! # Maps on cocenter pairs and torus invariants -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid.ReductiveObject

open GroupScheme GroupScheme.AlgebraicFundamentalGroup LocalDuality
open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {X Y X' Y' : ReductiveObject F} {W : UExtension F K}

section Squares

variable {G H I J Z U V T : GroupScheme (Spec (CommRingCat.of F))}

theorem schemeMap_square {z : Z ⟶ G} {u : U ⟶ H} {v : V ⟶ I} {t : T ⟶ J}
    {a : G ⟶ H} {b : H ⟶ J} {c : G ⟶ I} {d : I ⟶ J}
    {g : Z ⟶ U} {i : U ⟶ T} {j : Z ⟶ V} {k : V ⟶ T}
    {ha : z ≫ a = g ≫ u} {hb : u ≫ b = i ≫ t} {hc : z ≫ c = j ≫ v} {hd : v ≫ d = k ≫ t}
    (e : a ≫ b = c ≫ d) (x : SchemeRigidH1 W z) :
    schemeMap W u t b i hb (schemeMap W z u a g ha x) =
      schemeMap W v t d k hd (schemeMap W z v c j hc x) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  apply Subtype.ext
  funext w
  change (x.val.val w ≫ a.hom.hom) ≫ b.hom.hom = (x.val.val w ≫ c.hom.hom) ≫ d.hom.hom
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, e]

theorem schemeMap_id (z : Z ⟶ G) (x : SchemeRigidH1 W z) :
    schemeMap W z z (𝟙 G) (𝟙 Z) (by simp) x = x := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  apply Subtype.ext
  funext w
  change x.val.val w ≫ 𝟙 _ = _
  exact Category.comp_id _

theorem mapPlus_square {hX : X.IsValid K} {hY : Y.IsValid K}
    {hX' : X'.IsValid K} {hY' : Y'.IsValid K}
    {a : X.G ⟶ Y.G} {b : Y.G ⟶ Y'.G} {c : X.G ⟶ X'.G} {d : X'.G ⟶ Y'.G}
    {a' : X.Gbar ⟶ Y.Gbar} {b' : Y.Gbar ⟶ Y'.Gbar}
    {c' : X.Gbar ⟶ X'.Gbar} {d' : X'.Gbar ⟶ Y'.Gbar}
    {ha : X.q ≫ a' = a ≫ Y.q} {hb : Y.q ≫ b' = b ≫ Y'.q}
    {hc : X.q ≫ c' = c ≫ X'.q} {hd : X'.q ≫ d' = d ≫ Y'.q}
    (e : a' ≫ b' = c' ≫ d') (x : YbarPlusRed hX) :
    mapPlus hY hY' b b' hb (mapPlus hX hY a a' ha x) =
      mapPlus hX' hY' d d' hd (mapPlus hX hX' c c' hc x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [mapPlus_mk]
  apply congrArg (Submodule.Quotient.mk (p := augmentationImageRed hY'))
  exact (DFunLike.congr_fun (ReductiveLattice.fundamentalMap_comp (K := K) hX.reductive_bar
    hY.reductive_bar hY'.reductive_bar a' b') x).trans ((congrArg
    (fun l => fundamentalGroupMap F K _ _ hX.reductive_bar hY'.reductive_bar l x) e).trans
      (DFunLike.congr_fun (ReductiveLattice.fundamentalMap_comp (K := K) hX.reductive_bar
        hX'.reductive_bar hY'.reductive_bar c' d') x).symm)

theorem mapPlus_id (hX : X.IsValid K) (x : YbarPlusRed hX) :
    mapPlus hX hX (𝟙 _) (𝟙 _) (by simp) x = x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let a := chosenChoice F X.Gbar hX.reductive_bar
  have he := ((algebraicFundamentalGroupFunctor F K).1 X.Gbar hX.reductive_bar a a).trans
    ((algebraicFundamentalGroupComparison F K X.Gbar hX.reductive_bar).2.1 a)
  rw [mapPlus_mk]
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun he x)

end Squares

section Torus

variable {T U : TorusObject F} {i : TorusFamily W}
  {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}

omit [IsSepClosure F K] in
private theorem torus_map_mem (f : T.S ⟶ U.S) (b : T.Sbar ⟶ U.Sbar)
    (sq : T.q ≫ b = f ≫ U.q) (x : Ylat F K T.Sbar)
    (hx : YbarPlus.mk T.q x ∈ Submodule.torsion ℤ (YbarPlus T.q)) :
    YbarPlus.mk U.q (latticeMap b x) ∈ Submodule.torsion ℤ (YbarPlus U.q) := by
  have h : augmentationImage (K := K) T.q ≤ (augmentationImage U.q).comap (latticeMap b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, y, rfl⟩
    change latticeMap b (torusAction F K _ σ (latticeMap T.q y) - latticeMap T.q y) ∈
      augmentationImage U.q
    rw [map_sub, ← torusAction_latticeMap, ← latticeMap_comp_apply, sq, latticeMap_comp_apply]
    exact Submodule.subset_span ⟨σ, latticeMap f y, rfl⟩
  let m := (augmentationImage T.q).mapQ (augmentationImage U.q) (latticeMap b) h
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, ?_⟩
  change (n : ℤ) • YbarPlus.mk T.q x = 0 at hn
  change (n : ℤ) • m (YbarPlus.mk T.q x) = 0
  rw [← map_smul, hn, map_zero]

/-- Naturality of the inverse torus isomorphism in the reductive lattice model. -/
theorem torus_read_natural (hi : IsKalethaTorusFamily inv W i) (hT : T.IsValid K)
    (hU : U.IsValid K) (f : T.S ⟶ U.S) (b : T.Sbar ⟶ U.Sbar) (g : T.Z ⟶ U.Z)
    (hz : T.z ≫ CommGroupScheme.groupHom f = g ≫ U.z) (sq : T.q ≫ b = f ≫ U.q)
    (x : SchemeRigidH1 W T.z) :
    mapPlus hT.reductiveObject_valid hU.reductiveObject_valid
        (CommGroupScheme.groupHom f) (CommGroupScheme.groupHom b)
        (congrArg CommGroupScheme.groupHom sq) (hT.latticeEquiv ((i T hT).symm x)).val =
      (hU.latticeEquiv ((i U hU).symm
        (schemeMap W T.z U.z (CommGroupScheme.groupHom f) g hz x))).val := by
  obtain ⟨y, rfl⟩ := (i T hT).surjective x
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ y.val
  let y' : YbarPlusTor (K := K) U.q := ⟨YbarPlus.mk U.q (latticeMap b a),
    torus_map_mem f b sq a (by rw [show YbarPlus.mk T.q a = y.val from ha]; exact y.property)⟩
  rw [Equiv.symm_apply_apply, ← hi.natural T U hT hU f b g hz sq y y' a ha rfl,
    Equiv.symm_apply_apply, hT.latticeEquiv_val y a ha,
    hU.latticeEquiv_val y' (latticeMap b a) rfl, mapPlus_mk]
  exact congrArg Submodule.Quotient.mk
    (ReductiveLattice.fromTorusLattice_torus hT.isTorus_bar hU.isTorus_bar b a)

end Torus

namespace Cocenter

omit [IsSepClosure F K] in
private theorem descend {G H D E : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} {e : E ⟶ H}
    {p : G ⟶ S.toGrp} {q : H ⟶ T.toGrp}
    (hd : IsDerivedSubgroup d) (he : IsDerivedSubgroup e)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) p)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range e) q) (f : G ⟶ H) :
    ∃ a : S ⟶ T, p ≫ CommGroupScheme.groupHom a = f ≫ q := by
  have hk : kernelι p ≫ f ≫ q = 0 := by
    have hz : d ≫ f ≫ q = 0 := by
      rw [← Category.assoc, ← hd.map_comp he, Category.assoc, quotient_zero hq, comp_zero]
    have hmem : (kernelι p).hom.hom ∈ (SubgroupFunctor.range d).carrier _ := by
      rw [← hp.2.2.2]
      exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
    obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hmem
    apply Grp.hom_ext
    rw [Grp.comp_hom_hom (kernelι p), ← ha, Category.assoc, ← Grp.comp_hom_hom, hz]
    exact MonObj.comp_one _
  have := hp.1
  have := hp.2.1
  have := hp.2.2.1
  obtain ⟨a, ha, -⟩ := FppfHomDescent.existsUnique_hom p (f ≫ q) hk
  exact ⟨Additive.ofMul a, ha⟩

/-- A morphism of reductive pairs induces a morphism on their cocenter pairs. -/
theorem exists_maps (C : Cocenter X) (D : Cocenter Y) (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar)
    (g : X.Z ⟶ Y.Z) (hz : X.z ≫ f = g ≫ Y.z) (sq : X.q ≫ b = f ≫ Y.q) :
    ∃ (a : C.S ⟶ D.S) (e : C.Sbar ⟶ D.Sbar),
      C.f ≫ CommGroupScheme.groupHom a = f ≫ D.f ∧
      C.b ≫ CommGroupScheme.groupHom e = b ≫ D.b ∧
      C.torus.z ≫ CommGroupScheme.groupHom a = g ≫ D.torus.z ∧ C.q ≫ e = a ≫ D.q := by
  obtain ⟨a, ha⟩ := descend C.hd D.hd C.hf D.hf f
  obtain ⟨e, he⟩ := descend C.hdbar D.hdbar C.hb D.hb b
  refine ⟨a, e, ha, he, ?_, ?_⟩
  · change (X.z ≫ C.f) ≫ CommGroupScheme.groupHom a = g ≫ Y.z ≫ D.f
    rw [Category.assoc, ha, ← Category.assoc, hz, Category.assoc]
  · have h : C.f ≫ CommGroupScheme.groupHom C.q ≫ CommGroupScheme.groupHom e =
        C.f ≫ CommGroupScheme.groupHom a ≫ CommGroupScheme.groupHom D.q := by
      rw [← Category.assoc, ← C.sq, Category.assoc, he, ← Category.assoc, sq,
        Category.assoc, D.sq, ← Category.assoc C.f, ha, Category.assoc]
    have := C.hf.1
    have := C.hf.2.1
    have := C.hf.2.2.1
    suffices CommGroupScheme.groupHom C.q ≫ CommGroupScheme.groupHom e =
        CommGroupScheme.groupHom a ≫ CommGroupScheme.groupHom D.q from
      congrArg Additive.ofMul this
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    apply (cancel_epi C.f.hom.hom.left).mp
    exact congrArg (fun x => x.hom.hom.left) h

end Cocenter

end Langlands.Endoscopy.Rigid.ReductiveObject
