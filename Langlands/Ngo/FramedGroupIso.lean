import Langlands.Ngo.EtaleTwist
import Langlands.GroupScheme.SemidirectProduct

/-! # Descent of group isomorphisms on framed affine tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Ngo.EtaleRightTorsor

variable {S : Scheme.{u}} {D : Type v} [Group D] (ρ : EtaleRightTorsor S D)

/-- Arrows from affine schemes admitting a frame. -/
private def framed (X : Over S) : Presieve X :=
  fun T _ => IsAffine T.left ∧ Nonempty (ρ.F.obj (op T))

private theorem framed_cover (X : Over S) :
    Sieve.generate (framed ρ X) ∈ Scheme.etaleTopology.over S X := by
  obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback X.hom).locally_nonempty
  let 𝒱 : Scheme.Cover.{u} (Scheme.precoverage @Etale) X.left := 𝒰.bind fun i =>
    (𝒰.X i).affineOpenCover.openCover.changeProp (Q := @Etale) (fun _ => inferInstance)
  rw [GrothendieckTopology.mem_over_iff]
  apply (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr
  refine ⟨𝒱, ?_⟩
  rintro _ _ ⟨i⟩
  apply (Sieve.overEquiv_iff (Sieve.generate (framed ρ X)) (𝒱.f i)).mpr
  apply Sieve.le_generate
  let j : Over.mk (𝒱.f i ≫ X.hom) ⟶ (Over.map X.hom).obj (Over.mk (𝒰.f i.1)) :=
    Over.homMk ((𝒰.X i.1).affineOpenCover.f i.2) (Category.assoc _ _ _).symm
  exact ⟨inferInstanceAs (IsAffine (Spec ((𝒰.X i.1).affineOpenCover.X i.2))),
    ⟨ρ.F.map j.op (h𝒰 i.1).some⟩⟩

private theorem framed_sheaf (X Y : Over S) :
    Presieve.IsSheafFor (yoneda.obj Y) (framed ρ X) := by
  let : Scheme.etaleTopology.{u}.Subcanonical :=
    .of_le Scheme.etaleTopology_le_proetaleTopology
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.etaleTopology.over S) (yoneda.obj Y)).isSheafFor _ (framed_cover ρ X)

/-- Maps over the base agree if they agree on affine tests carrying a frame. -/
theorem framedAffine_ext {X Y : Over S} {f g : X ⟶ Y}
    (h : ∀ {T : Over S} [IsAffine T.left], ρ.F.obj (op T) →
      ∀ x : T ⟶ X, x ≫ f = x ≫ g) : f = g := by
  apply (framed_sheaf ρ X Y).isSeparatedFor.ext
  rintro T x ⟨ha, ⟨s⟩⟩
  exact h s x

private theorem framedHom {X Y : Over S}
    (e : ∀ {T : Over S} [IsAffine T.left], ρ.F.obj (op T) → (T ⟶ X) → (T ⟶ Y))
    (hn : ∀ {T V : Over S} [IsAffine T.left] [IsAffine V.left] (i : V ⟶ T)
      (s : ρ.F.obj (op T)) (x : T ⟶ X), e (ρ.F.map i.op s) (i ≫ x) = i ≫ e s x)
    (hc : ∀ {T : Over S} [IsAffine T.left] (s : ρ.F.obj (op T)) (d : D) (x : T ⟶ X),
      e (ρ.act s (LocallyConstant.const T.left d)) x = e s x) :
    ∃ f : X ⟶ Y, ∀ {T : Over S} [IsAffine T.left] (s : ρ.F.obj (op T)) (x : T ⟶ X),
      x ≫ f = e s x := by
  have compatible {T V U : Over S} [IsAffine T.left] [IsAffine V.left]
      (i : U ⟶ T) (j : U ⟶ V) (s : ρ.F.obj (op T)) (t : ρ.F.obj (op V))
      (x : T ⟶ X) (y : V ⟶ X) (h : i ≫ x = j ≫ y) : i ≫ e s x = j ≫ e t y := by
    obtain ⟨d, hd, _⟩ := ρ.simply_transitive (ρ.F.map j.op t) (ρ.F.map i.op s)
    apply Over.OverMorphism.ext
    apply Scheme.hom_ext_of_forall
    intro z
    obtain ⟨_, ⟨W₀, hW, rfl⟩, hz, hw⟩ := U.left.isBasis_affineOpens.exists_subset_of_mem_open
      (show z ∈ {w | d w = d z} from rfl) (d.isLocallyConstant.isOpen_fiber (d z))
    let W : U.left.Opens := W₀
    refine ⟨W, hz, ?_⟩
    let a : Over.mk (W.ι ≫ U.hom) ⟶ U := Over.homMk W.ι rfl
    have : IsAffine (Over.mk (W.ι ≫ U.hom)).left := hW
    have hd' : d.comap a.left.base.hom = LocallyConstant.const W.toScheme (d z) := by
      ext w
      exact hw w.property
    have he : a ≫ i ≫ e s x = a ≫ j ≫ e t y := by
      rw [← Category.assoc, ← Category.assoc a j, ← hn, ← hn, Category.assoc, h,
        Category.assoc a j, op_comp, op_comp, ρ.F.map_comp, ρ.F.map_comp,
        types_comp_apply, types_comp_apply, ← hd, ρ.restrict_act, hd']
      exact hc _ (d z) _
    exact congrArg CommaMorphism.left he
  let m : Presieve.FamilyOfElements (yoneda.obj Y) (framed ρ X) :=
    fun T x hx => @e T hx.1 hx.2.some x
  have hm : m.Compatible := by
    intro T V U i j x y hx hy h
    have : IsAffine T.left := hx.1
    have : IsAffine V.left := hy.1
    exact compatible i j hx.2.some hy.2.some x y h
  obtain ⟨f, hf, _⟩ := framed_sheaf ρ X Y m hm
  refine ⟨f, ?_⟩
  intro T _ s x
  let hx : framed ρ X x := ⟨inferInstance, ⟨s⟩⟩
  refine (hf x hx).trans ?_
  simpa only [Category.id_comp] using compatible (𝟙 T) (𝟙 T) hx.2.some s x x rfl

private theorem framedIso {M N : GroupScheme S}
    (e : ∀ {T : Over S} [IsAffine T.left], ρ.F.obj (op T) → ((T ⟶ M.X) ≃* (T ⟶ N.X)))
    (hn : ∀ {T V : Over S} [IsAffine T.left] [IsAffine V.left] (i : V ⟶ T)
      (s : ρ.F.obj (op T)) (x : T ⟶ M.X), e (ρ.F.map i.op s) (i ≫ x) = i ≫ e s x)
    (hc : ∀ {T : Over S} [IsAffine T.left] (s : ρ.F.obj (op T)) (d : D) (x : T ⟶ M.X),
      e (ρ.act s (LocallyConstant.const T.left d)) x = e s x) :
    ∃! g : M ≅ N, ∀ {T : Over S} [IsAffine T.left] (s : ρ.F.obj (op T)) (x : T ⟶ M.X),
      x ≫ g.hom.hom.hom = e s x := by
  obtain ⟨f, hf⟩ := ρ.framedHom (X := M.X) (Y := N.X) (fun s x => e s x) hn hc
  obtain ⟨g, hg⟩ := ρ.framedHom (X := N.X) (Y := M.X) (fun s y => (e s).symm y) (by
    intro T V _ _ i s y
    apply (e (ρ.F.map i.op s)).injective
    rw [MulEquiv.apply_symm_apply, hn, MulEquiv.apply_symm_apply]) (by
    intro T _ s d y
    apply (e (ρ.act s (LocallyConstant.const T.left d))).injective
    rw [MulEquiv.apply_symm_apply, hc, MulEquiv.apply_symm_apply])
  let i : M.X ≅ N.X := {
    hom := f
    inv := g
    hom_inv_id := by
      apply ρ.framedAffine_ext
      intro T _ s x
      rw [← Category.assoc, hf s, hg s, MulEquiv.symm_apply_apply, Category.comp_id]
    inv_hom_id := by
      apply ρ.framedAffine_ext
      intro T _ s y
      rw [← Category.assoc, hg s, hf s, MulEquiv.apply_symm_apply, Category.comp_id] }
  have : IsMonHom i.hom := Semidirect.isMonHom_of_mul_comp i.hom (by
    intro T x y
    apply ρ.framedAffine_ext
    intro V _ s z
    change z ≫ (x * y) ≫ f = z ≫ ((x ≫ f) * (y ≫ f))
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      MonObj.comp_mul, hf s, hf s, hf s, map_mul])
  refine ⟨Grp.mkIso' i, fun s x => hf s x, ?_⟩
  intro j hj
  apply Iso.ext
  apply Grp.hom_ext
  apply ρ.framedAffine_ext
  intro T _ s x
  exact (hj s x).trans (hf s x).symm

/-- Natural group equivalences on affine tests with a frame and a parameter descend
to an isomorphism over the parameter scheme. It suffices to check independence
under constant changes of frame. -/
theorem framedGroupIso {C : Over S} {M N : GroupScheme C.left}
    (e : ∀ {T : Over S} [IsAffine T.left] (_s : ρ.F.obj (op T)) (c : T ⟶ C),
      (Over.mk c.left ⟶ M.X) ≃* (Over.mk c.left ⟶ N.X))
    (hn : ∀ {T V : Over S} [IsAffine T.left] [IsAffine V.left] (i : V ⟶ T)
      (s : ρ.F.obj (op T)) (c : T ⟶ C) (y : Over.mk c.left ⟶ M.X),
      e (ρ.F.map i.op s) (i ≫ c)
          ((Over.homMk i.left (show i.left ≫ c.left = (i ≫ c).left from rfl) :
            Over.mk (i ≫ c).left ⟶ Over.mk c.left) ≫ y) =
        (Over.homMk i.left (show i.left ≫ c.left = (i ≫ c).left from rfl) :
          Over.mk (i ≫ c).left ⟶ Over.mk c.left) ≫ e s c y)
    (hc : ∀ {T : Over S} [IsAffine T.left] (s : ρ.F.obj (op T)) (d : D)
      (c : T ⟶ C) (y : Over.mk c.left ⟶ M.X),
      e (ρ.act s (LocallyConstant.const T.left d)) c y = e s c y) :
    ∃! g : M ≅ N, ∀ {T : Over S} [IsAffine T.left] (s : ρ.F.obj (op T))
      (c : T ⟶ C) (y : Over.mk c.left ⟶ M.X), y ≫ g.hom.hom.hom = e s c y := by
  have hn' {T V : Over S} [IsAffine T.left] [IsAffine V.left] (i : V ⟶ T)
      (s : ρ.F.obj (op T)) (c : T ⟶ C) (b : V ⟶ C) (h : i ≫ c = b)
      (y : Over.mk c.left ⟶ M.X) :
      e (ρ.F.map i.op s) b
          ((Over.homMk i.left (congrArg Over.Hom.left h) : Over.mk b.left ⟶ Over.mk c.left) ≫ y) =
        (Over.homMk i.left (congrArg Over.Hom.left h) :
          Over.mk b.left ⟶ Over.mk c.left) ≫ e s c y := by
    cases h
    exact hn i s c y
  let p (T : Over C.left) : (Over.map C.hom).obj T ⟶ C := Over.homMk T.hom rfl
  let e' {T : Over C.left} [h : IsAffine T.left] (s : (ρ.pullback C.hom).F.obj (op T)) :
      (T ⟶ M.X) ≃* (T ⟶ N.X) := @e ((Over.map C.hom).obj T) h s (p T)
  obtain ⟨g, hg, hu⟩ := (ρ.pullback C.hom).framedIso (M := M) (N := N) e' (by
    intro T V hT hV i s y
    exact @hn' _ _ hT hV ((Over.map C.hom).map i) s (p T) (p V)
      (Over.OverMorphism.ext i.w) y) (by
    intro T hT s d y
    exact @hc ((Over.map C.hom).obj T) hT s d (p T) y)
  refine ⟨g, ?_, ?_⟩
  · intro T hT s c y
    let U := Over.mk c.left
    have : IsAffine U.left := hT
    let i : T ≅ (Over.map C.hom).obj U := Over.isoMk (Iso.refl _) c.w
    let t := ρ.F.map i.inv.op s
    have ht : ρ.F.map i.hom.op t = s := by
      dsimp only [t]
      rw [← types_comp_apply, ← ρ.F.map_comp, ← op_comp, i.hom_inv_id, op_id,
        ρ.F.map_id, types_id_apply]
    have hi : i.hom ≫ p U = c := Over.OverMorphism.ext (Category.id_comp _)
    have h := @hn' ((Over.map C.hom).obj U) T hT hT i.hom t (p U) c hi y
    change e (ρ.F.map i.hom.op t) c (𝟙 U ≫ y) = 𝟙 U ≫ e' (T := U) t y at h
    rw [ht, Category.id_comp, Category.id_comp] at h
    exact (hg (T := U) t y).trans h.symm
  · intro j hj
    apply hu
    intro T hT s y
    exact @hj ((Over.map C.hom).obj T) hT s (p T) y

end Langlands.Ngo.EtaleRightTorsor
