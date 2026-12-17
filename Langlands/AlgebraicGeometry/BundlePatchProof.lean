import Langlands.AlgebraicGeometry.BundlePatch.Glue

/-! # Beauville–Laszlo gluing on a Cartier square -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite Function
open AlgebraicGeometry.Scheme.Modules Langlands.Scheme.Modules
open Langlands.GroupScheme.FppfTorsor

namespace Langlands.AlgebraicGeometry.BundlePatch

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {S : Scheme.{u}} {I : S.IdealSheafData} {U D K : Over S} {i : K ⟶ U} {j : K ⟶ D}

private lemma affine_overlap (h : IsCartierPatch I i j) : IsAffineHom K.hom := by
  have := Cartier.affine_open h
  have : IsAffineHom i.left := MorphismProperty.of_isPullback h.overlap.flip h.affine
  rw [← Over.w i]
  infer_instance

private lemma extends_compareEdge (X : Comparison i j) [X.left.IsQuasicoherent] [IsIso X.hom]
    [IsAffineHom U.hom] [IsAffineHom K.hom] (V : S.AffineZariskiSite) :
    Extends (M := Γ(X.left, U.hom ⁻¹ᵁ V.1)) (X := Γ((pullback j.left).obj X.right, K.hom ⁻¹ᵁ V.1))
      (i.left.appLE _ _ (AffinePatching.preimage i V.1).ge) ((compareEdge X).app V.1) := by
  have hb := (ConcreteCategory.isIso_iff_bijective (X.hom.app (K.hom ⁻¹ᵁ V.1))).mp inferInstance
  exact (extendsLE i.left X.left (AffinePatching.preimage i V.1).ge (V.2.preimage K.hom)
    (V.2.preimage U.hom)).post (X.hom.val.app (op (K.hom ⁻¹ᵁ V.1))).hom hb

/-- On a principal chart the two projections exhibit the bundles on the pieces
as extensions of scalars of the finite projective module of matching sections. -/
private lemma effective (h : IsCartierPatch I i j) (X : Patch i j) (V : S.AffineZariskiSite)
    (hv : Cartier.LocalPatch U D V) :
    (Module.Finite Γ(S, V.1) Γ(glue X.obj, V.1) ∧ Module.Projective Γ(S, V.1) Γ(glue X.obj, V.1)) ∧
    Extends (X := Γ(X.obj.left, U.hom ⁻¹ᵁ V.1)) (U.hom.app V.1) ((fst X.obj).app V.1) ∧
    Extends (X := Γ(X.obj.right, D.hom ⁻¹ᵁ V.1)) (D.hom.app V.1) ((snd X.obj).app V.1) := by
  have := Cartier.affine_open h
  have := h.affine
  have := affine_overlap h
  have := quasicoherent X.property.1
  have := quasicoherent X.property.2.1
  have := X.property.2.2
  obtain ⟨hfin, hproj⟩ := finite_projective_sections X.property.1 (V.2.preimage U.hom)
  obtain ⟨hfin, hproj⟩ := finite_projective_sections X.property.2.1 (V.2.preimage D.hom)
  exact pairs_effective (A := Γ(S, V.1)) (B := Γ(U.left, U.hom ⁻¹ᵁ V.1))
    (C := Γ(D.left, D.hom ⁻¹ᵁ V.1)) (D := Γ(K.left, K.hom ⁻¹ᵁ V.1))
    (M := Γ(glue X.obj, V.1)) (X := Γ(X.obj.left, U.hom ⁻¹ᵁ V.1))
    (Y := Γ(X.obj.right, D.hom ⁻¹ᵁ V.1)) (Z := Γ((pullback j.left).obj X.obj.right, K.hom ⁻¹ᵁ V.1))
    (a := (fst X.obj).app V.1) (b := (snd X.obj).app V.1)
    hv (AffinePatching.isPushout_comap h.overlap V)
    (map_add _) (fun r x => (fst X.obj).app_smul r x)
    (map_add _) (fun r x => (snd X.obj).app_smul r x)
    (extends_compareEdge X.obj V)
    (extendsLE j.left X.obj.right (AffinePatching.preimage j V.1).ge (V.2.preimage K.hom)
      (V.2.preimage D.hom)) (pairs X.obj V.1)

private lemma glue_bundle (h : IsCartierPatch I i j) (X : Patch i j) :
    finiteLocallyFree S (glue X.obj) := by
  have := Cartier.affine_open h
  have := h.affine
  have := affine_overlap h
  have := quasicoherent X.property.1
  have := quasicoherent X.property.2.1
  have := glue_qc X.obj
  apply locallyFree_of_sections
  intro x
  obtain ⟨V, hx, hv⟩ := Cartier.covers_localPatch h x
  exact ⟨V.1, hx, V.2, (effective h X V hv).1⟩

/-- A map out of an inverse image is invertible if its adjoint exhibits
extension of scalars on a cover by affine opens with affine inverse image. -/
private lemma iso_of_adj {T : Scheme.{u}} (f : T ⟶ S) [IsAffineHom f]
    {M : S.Modules} [M.IsQuasicoherent] {N : T.Modules} [N.IsQuasicoherent]
    (a : (pullback f).obj M ⟶ N)
    (H : ∀ x : T, ∃ V : S.AffineZariskiSite, f x ∈ V.1 ∧
      Extends (X := Γ(N, f ⁻¹ᵁ V.1)) (f.app V.1) ((adj f a).app V.1)) : IsIso a := by
  apply iso_of_sections
  intro x
  obtain ⟨V, hx, he⟩ := H x
  exact ⟨f ⁻¹ᵁ V.1, hx, V.2.preimage f,
    (extendsApp f M (V.2.preimage f) V.2).bijective he
      (a.val.app (op (f ⁻¹ᵁ V.1))).hom (fun m => (adj_app f a V.1 m).symm)⟩

private lemma essSurj (h : IsCartierPatch I i j) : (restrict i j).EssSurj := by
  have := Cartier.affine_open h
  have := h.affine
  constructor
  intro X
  have := quasicoherent X.property.1
  have := quasicoherent X.property.2.1
  have hg := glue_bundle h X
  have := quasicoherent hg
  have : IsIso (comparison X.obj).left := by
    apply iso_of_adj U.hom (M := glue X.obj)
    intro x
    obtain ⟨V, hx, hv⟩ := Cartier.covers_localPatch h (U.hom x)
    refine ⟨V, hx, ?_⟩
    rw [adj_left]
    exact (effective h X V hv).2.1
  have : IsIso (comparison X.obj).right := by
    apply iso_of_adj D.hom (M := glue X.obj)
    intro x
    obtain ⟨V, hx, hv⟩ := Cartier.covers_localPatch h (D.hom x)
    refine ⟨V, hx, ?_⟩
    rw [adj_right]
    exact (effective h X V hv).2.2
  exact ⟨⟨glue X.obj, hg⟩, ⟨ObjectProperty.isoMk _ (Comma.isoMk
    (asIso (comparison X.obj).left) (asIso (comparison X.obj).right) (comparison X.obj).w)⟩⟩

private lemma bijective_of_pairs {M N X Y Z : Type u} {a : M → X} {b : M → Y}
    {a' : N → X} {b' : N → Y} {c : X → Z} {d : Y → Z}
    (hm : Pairs a b c d) (hn : Pairs a' b' c d) (f : M → N)
    (ha : ∀ m, a' (f m) = a m) (hb : ∀ m, b' (f m) = b m) : Bijective f := by
  constructor
  · intro x y e
    apply (hm.2 (a y) (b y) (hm.1 y)).unique _ (And.intro rfl rfl)
    rw [← ha x, ← hb x, e, ha, hb]
    exact ⟨rfl, rfl⟩
  · intro n
    obtain ⟨m, ⟨hx, hy⟩, _⟩ := hm.2 _ _ (hn.1 n)
    exact ⟨m, (hn.2 _ _ (hn.1 n)).unique ⟨(ha m).trans hx, (hb m).trans hy⟩ ⟨rfl, rfl⟩⟩

/-- The matching sheaf recovers each bundle on the base, via the canonical map. -/
private lemma unit_iso (h : IsCartierPatch I i j) (M : Bundle S) : IsIso (unit i j M.obj) := by
  have := Cartier.affine_open h
  have := h.affine
  have := affine_overlap h
  have := quasicoherent M.property
  let X := (compareModules i j).obj M.obj
  have : X.left.IsQuasicoherent := quasicoherent ((pull U.hom).obj M).property
  have : X.right.IsQuasicoherent := quasicoherent ((pull D.hom).obj M).property
  have : IsIso X.hom := inferInstanceAs (IsIso ((overlapIso i j).hom.app M.obj))
  have := glue_qc X
  apply iso_of_sections
  intro x
  obtain ⟨V, hx, hv⟩ := Cartier.covers_localPatch h x
  obtain ⟨hfin, hproj⟩ := finite_projective_sections M.property V.2
  have hm := pairs_of_extensions (A := Γ(S, V.1)) (B := Γ(U.left, U.hom ⁻¹ᵁ V.1))
    (C := Γ(D.left, D.hom ⁻¹ᵁ V.1)) (D := Γ(K.left, K.hom ⁻¹ᵁ V.1))
    (M := Γ(M.obj, V.1)) (X := Γ(X.left, U.hom ⁻¹ᵁ V.1))
    (Y := Γ(X.right, D.hom ⁻¹ᵁ V.1)) (Z := Γ((pullback j.left).obj X.right, K.hom ⁻¹ᵁ V.1))
    hv (AffinePatching.isPushout_comap h.overlap V)
    (extendsApp U.hom M.obj (V.2.preimage U.hom) V.2)
    (extendsApp D.hom M.obj (V.2.preimage D.hom) V.2)
    (extends_compareEdge X V)
    (extendsLE j.left X.right (AffinePatching.preimage j V.1).ge (V.2.preimage K.hom)
      (V.2.preimage D.hom)) (overlap_app i j M.obj V.1)
  refine ⟨V.1, hx, V.2, bijective_of_pairs hm (pairs X V.1) _ ?_ ?_⟩
  · intro m
    exact congrArg (fun k => Scheme.Modules.Hom.app k V.1 m)
      (lift_fst (M := M.obj) (X := X) (𝟙 X))
  · intro m
    exact congrArg (fun k => Scheme.Modules.Hom.app k V.1 m)
      (lift_snd (M := M.obj) (X := X) (𝟙 X))

private lemma faithful (h : IsCartierPatch I i j) : (restrict i j).Faithful := by
  constructor
  intro M N f g he
  have := unit_iso h N
  apply ObjectProperty.hom_ext
  rw [← cancel_mono (unit i j N.obj), ← lift_map, ← lift_map]
  have e : (compareModules i j).map f.hom = (compareModules i j).map g.hom :=
    congrArg (fun k => k.hom) he
  rw [e]

private lemma full (h : IsCartierPatch I i j) : (restrict i j).Full := by
  constructor
  intro M N f
  have := unit_iso h N
  let g := lift (M := M.obj) (X := (compareModules i j).obj N.obj) f.hom
  refine ⟨ObjectProperty.homMk (g ≫ inv (unit i j N.obj)), ?_⟩
  apply ObjectProperty.hom_ext
  apply lift_injective (M := M.obj) (X := (compareModules i j).obj N.obj)
  change lift ((compareModules i j).map (g ≫ inv (unit i j N.obj))) = g
  rw [lift_map, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Restriction across a Cartier square is an equivalence on vector bundles. -/
theorem cartierStatement : CartierStatement.{u} := by
  intro S I U D K i j h
  exact ⟨faithful h, full h, essSurj h⟩

end Langlands.AlgebraicGeometry.BundlePatch
