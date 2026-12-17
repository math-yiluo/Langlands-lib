import Langlands.Ngo.Endoscopy.Induction

/-! # Inducing an étale torsor by a homomorphism of discrete groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Ngo.EtaleRightTorsor

universe u v

namespace Induction

variable {X : Scheme.{u}} {D E F : Type v} [Group D] [Group E] [Group F]
  {S T U : Over X}

/-- The sieve of tests admitting a frame of `P`. -/
def framed (P : EtaleRightTorsor X D) (T : Over X) : Sieve T where
  arrows := fun S _ => Nonempty (P.F.obj (op S))
  downward_closed hp k := hp.map (P.F.map k.op)

lemma framed_cover (P : EtaleRightTorsor X D) (T : Over X) :
    framed P T ∈ Scheme.etaleTopology.over X T := by
  obtain ⟨𝒰, hp⟩ := (P.pullback T.hom).locally_nonempty
  rw [GrothendieckTopology.mem_over_iff]
  apply Scheme.mem_grothendieckTopology_iff.mpr
  refine ⟨𝒰, ?_⟩
  rintro _ _ ⟨i⟩
  apply (Sieve.overEquiv_iff _ _).mpr
  exact hp i

variable {H : (Over X)ᵒᵖ ⥤ Type (max u v)}

lemma ext_on_frames (P : EtaleRightTorsor X D)
    (hH : Presheaf.IsSheaf (Scheme.etaleTopology.over X) H)
    {x y : H.obj (op T)} (h : ∀ {S : Over X} (k : S ⟶ T), P.F.obj (op S) →
      H.map k.op x = H.map k.op y) : x = y := by
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp hH) _ (framed_cover P T)).isSeparatedFor.ext
  intro S k hp
  exact h k (Classical.choice hp)

/-- A natural rule on framed tests descends as soon as translating the frame
leaves the result unchanged. -/
lemma descend (P : EtaleRightTorsor X D)
    (hH : Presheaf.IsSheaf (Scheme.etaleTopology.over X) H)
    (x : ∀ {S : Over X}, (S ⟶ T) → P.F.obj (op S) → H.obj (op S))
    (compat : ∀ {S U : Over X} (k : S ⟶ T) (l : U ⟶ S) (p : P.F.obj (op S)),
      H.map l.op (x k p) = x (l ≫ k) (P.F.map l.op p))
    (inv : ∀ {S : Over X} (k : S ⟶ T) (p : P.F.obj (op S)) (d : LocallyConstant S.left D),
      x k (P.act p d) = x k p) :
    ∃ y : H.obj (op T), ∀ {S : Over X} (k : S ⟶ T) (p : P.F.obj (op S)),
      H.map k.op y = x k p := by
  have indep {S : Over X} (k : S ⟶ T) (p q : P.F.obj (op S)) : x k p = x k q := by
    obtain ⟨d, hd, _⟩ := P.simply_transitive q p
    rw [← hd, inv]
  let a : Presieve.FamilyOfElements H (framed P T).arrows := fun _ k hp =>
    x k (Classical.choice hp)
  have ha : a.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro S U k l hp
    unfold a
    rw [compat]
    apply indep
  obtain ⟨y, hy, _⟩ := ((isSheaf_iff_isSheaf_of_type _ _).mp hH) _ (framed_cover P T) a ha
  exact ⟨y, fun k p => (hy k ⟨p⟩).trans (indep k _ p)⟩

/-- The unique right translation from `p` to `q`. -/
def coord (P : EtaleRightTorsor X D) (p q : P.F.obj (op T)) : LocallyConstant T.left D :=
  (P.simply_transitive p q).choose

variable (P : EtaleRightTorsor X D)

lemma act_coord (p q : P.F.obj (op T)) : P.act p (coord P p q) = q :=
  (P.simply_transitive p q).choose_spec.1

lemma coord_eq {p q : P.F.obj (op T)} {d : LocallyConstant T.left D}
    (hd : P.act p d = q) : coord P p q = d :=
  (P.simply_transitive p q).unique (act_coord P p q) hd

lemma coord_restrict (k : S ⟶ T) (p q : P.F.obj (op T)) :
    coord P (P.F.map k.op p) (P.F.map k.op q) = (coord P p q).comap k.left.base.hom := by
  apply coord_eq
  rw [← P.restrict_act, act_coord]

lemma coord_left (p q : P.F.obj (op T)) (d : LocallyConstant T.left D) :
    coord P (P.act p d) q = d⁻¹ * coord P p q := by
  apply coord_eq
  rw [P.act_mul, mul_inv_cancel_left, act_coord]

lemma coord_right (p q : P.F.obj (op T)) (d : LocallyConstant T.left D) :
    coord P p (P.act q d) = coord P p q * d := by
  apply coord_eq
  rw [← P.act_mul, act_coord]

variable (f : D →* E)

/-- Coordinates of a section of the contracted product in every local frame.
A frame change acts on the left, leaving a right action available. -/
@[ext] structure Coordinates (T : Over X) where
  val {S : Over X} : (S ⟶ T) → P.F.obj (op S) → LocallyConstant S.left E
  natural {S U : Over X} (k : S ⟶ T) (l : U ⟶ S) (p : P.F.obj (op S)) :
    (val k p).comap l.left.base.hom = val (l ≫ k) (P.F.map l.op p)
  change {S : Over X} (k : S ⟶ T) (p : P.F.obj (op S)) (d : LocallyConstant S.left D) :
    val k (P.act p d) = (LocallyConstant.map f d)⁻¹ * val k p

variable {P f}

namespace Coordinates

variable (x y : Coordinates P f T)

/-- Restriction along a map of tests. -/
def restrict (k : S ⟶ T) : Coordinates P f S where
  val l p := x.val (l ≫ k) p
  natural l m p := by rw [x.natural, Category.assoc]
  change l := x.change (l ≫ k)

/-- Translation of all the coordinates on the right. -/
def translate (e : LocallyConstant T.left E) : Coordinates P f T where
  val k p := x.val k p * e.comap k.left.base.hom
  natural k l p := by
    rw [← x.natural]
    rfl
  change k p d := by rw [x.change, mul_assoc]

lemma simply_transitive : ∃! e, x.translate e = y := by
  obtain ⟨e, he⟩ := descend (T := T) P (constant_isSheaf X E)
    (fun k p => (x.val k p)⁻¹ * y.val k p)
    (by
      intro S U k l p
      rw [← x.natural, ← y.natural]
      rfl)
    (by
      intro S k p d
      rw [x.change, y.change, mul_inv_rev, mul_assoc, inv_mul_cancel_left])
  refine ⟨e, ?_, ?_⟩
  · apply Coordinates.ext
    funext S k p
    exact (inv_mul_eq_iff_eq_mul.mp (he k p).symm).symm
  · intro e' he'
    apply ext_on_frames P (constant_isSheaf X E)
    intro S k p
    rw [he, ← he']
    exact (inv_mul_cancel_left (x.val k p) (e'.comap k.left.base.hom)).symm

/-- The index of all tests can be large. A single section, when one exists,
identifies every section with a locally constant function. -/
instance small (P : EtaleRightTorsor X D) (f : D →* E) (T : Over X) :
    Small.{max u v} (Coordinates P f T) := by
  by_cases h : Nonempty (Coordinates P f T)
  · obtain ⟨x⟩ := h
    exact small_of_surjective (f := x.translate) (fun y => (x.simply_transitive y).exists)
  · have := not_nonempty_iff.mp h
    infer_instance

variable (P f)

/-- The section associated with `p` has coordinate `f(d)` in a frame `q`
when the restriction of `p` equals `q d`. -/
def ofFrame (p : P.F.obj (op T)) : Coordinates P f T where
  val k q := LocallyConstant.map f (coord P q (P.F.map k.op p))
  natural k l q := by
    rw [op_comp, Functor.map_comp, types_comp_apply, coord_restrict]
    rfl
  change k q d := by
    rw [coord_left]
    exact (map_mul (LocallyConstant.mapMonoidHom f) d⁻¹ _).trans (by rw [map_inv]; rfl)

/-- The presheaf before shrinking the universe. -/
def presheaf : (Over X)ᵒᵖ ⥤ Type (max (u+1) v) where
  obj T := Coordinates P f T.unop
  map k := ↾(fun x => x.restrict k.unop)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Coordinates.ext
    funext S k p
    change x.val (k ≫ 𝟙 _) p = x.val k p
    rw [Category.comp_id]
  map_comp k l := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Coordinates.ext
    funext S m p
    change x.val (m ≫ l.unop ≫ k.unop) p = x.val ((m ≫ l.unop) ≫ k.unop) p
    rw [Category.assoc]

variable {P f}

lemma presheaf_map (k : S ⟶ T) (x : Coordinates P f T) :
    (presheaf P f).map k.op x = x.restrict k := rfl

lemma restrict_val (k : S ⟶ T) (l : U ⟶ S) (p : P.F.obj (op U)) :
    (x.restrict k).val l p = x.val (l ≫ k) p := rfl

section Gluing

set_option backward.isDefEq.respectTransparency false

variable {A : Sieve T} (hA : A ∈ Scheme.etaleTopology.over X T)
  (z : Presieve.FamilyOfElements (presheaf P f) A.arrows) (hz : z.Compatible)

/-- The identity coordinate of a member of a matching family. -/
def localVal (k : S ⟶ T) (hk : A k) (p : P.F.obj (op S)) : LocallyConstant S.left E :=
  (z k hk).val (𝟙 S) p

include hz in
lemma localVal_res (k : S ⟶ T) (hk : A k) (l : U ⟶ S) (p : P.F.obj (op S)) :
    (localVal z k hk p).comap l.left.base.hom =
      localVal z (l ≫ k) (A.downward_closed hk l) (P.F.map l.op p) := by
  unfold localVal
  rw [(z k hk).natural, hz.to_sieveCompatible k l hk, presheaf_map, restrict_val,
    Category.comp_id, Category.id_comp]

include hA hz in
/-- In a given frame, glue the coordinates over the pulled back sieve. -/
lemma glue_val (k : S ⟶ T) (p : P.F.obj (op S)) :
    ∃ e : LocallyConstant S.left E, ∀ {U : Over X} (l : U ⟶ S) (hl : A (l ≫ k)),
      e.comap l.left.base.hom = localVal z (l ≫ k) hl (P.F.map l.op p) := by
  let a : Presieve.FamilyOfElements (constant X E) (A.pullback k).arrows :=
    fun _ l hl => localVal z (l ≫ k) hl (P.F.map l.op p)
  have ha : a.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro U V l m hl
    change localVal z ((m ≫ l) ≫ k) _ (P.F.map (m ≫ l).op p) =
      (localVal z (l ≫ k) hl (P.F.map l.op p)).comap m.left.base.hom
    rw [localVal_res z hz, op_comp, Functor.map_comp, types_comp_apply]
    simp only [Category.assoc]
  exact (((isSheaf_iff_isSheaf_of_type _ _).mp (constant_isSheaf X E)) _
    ((Scheme.etaleTopology.over X).pullback_stable k hA) a ha).exists

include hA in
omit [Group E] in
lemma ext_comap (k : S ⟶ T) {e e' : LocallyConstant S.left E}
    (h : ∀ {U : Over X} (l : U ⟶ S), A (l ≫ k) →
      e.comap l.left.base.hom = e'.comap l.left.base.hom) : e = e' := by
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp (constant_isSheaf X E)) _
    ((Scheme.etaleTopology.over X).pullback_stable k hA)).isSeparatedFor.ext
  exact fun _ l hl => h l hl

/-- The transition law and naturality can both be checked after restriction
along the cover used to glue the individual coordinates. -/
lemma isSheaf (P : EtaleRightTorsor X D) (f : D →* E) :
    Presieve.IsSheaf (Scheme.etaleTopology.over X) (presheaf P f) := by
  intro T A hA z hz
  choose e he using fun {S : Over X} (k : S ⟶ T) (p : P.F.obj (op S)) =>
    glue_val hA z hz k p
  have hn {S U : Over X} (k : S ⟶ T) (l : U ⟶ S) (p : P.F.obj (op S)) :
      (e k p).comap l.left.base.hom = e (l ≫ k) (P.F.map l.op p) := by
    apply ext_comap hA (l ≫ k)
    intro V m hm
    change (e k p).comap (m ≫ l).left.base.hom = _
    rw [he _ _ m hm, he _ _ (m ≫ l) (by rwa [Category.assoc]),
      op_comp, Functor.map_comp, types_comp_apply]
    simp only [Category.assoc]
  have hc {S : Over X} (k : S ⟶ T) (p : P.F.obj (op S)) (d : LocallyConstant S.left D) :
      e k (P.act p d) = (LocallyConstant.map f d)⁻¹ * e k p := by
    apply ext_comap hA k
    intro U l hl
    change _ = (LocallyConstant.map f (d.comap l.left.base.hom))⁻¹ *
      (e k p).comap l.left.base.hom
    rw [he _ _ l hl, he _ _ l hl, P.restrict_act]
    exact (z (l ≫ k) hl).change _ _ _
  let w : Coordinates P f T := ⟨e, hn, hc⟩
  refine ⟨w, ?_, ?_⟩
  · intro S k hk
    apply Coordinates.ext
    funext U l p
    change e (l ≫ k) p = (z k hk).val l p
    have hi := he (l ≫ k) p (𝟙 U) (by rw [Category.id_comp]; exact A.downward_closed hk l)
    simp only [Category.id_comp, op_id] at hi
    rw [P.F.map_id] at hi
    rw [localVal, hz.to_sieveCompatible k l hk, presheaf_map, restrict_val, Category.id_comp] at hi
    exact hi
  · intro t ht
    apply Coordinates.ext
    funext S k p
    apply ext_comap hA k
    intro U l hl
    change ((t : Coordinates P f T).val k p).comap l.left.base.hom = (e k p).comap l.left.base.hom
    rw [t.natural, he _ _ l hl, localVal, ← ht (l ≫ k) hl, presheaf_map,
      restrict_val, Category.id_comp]

end Gluing

variable (P f)

/-- Realize the coordinates in the universe of sections of a torsor. -/
def shrink (T : Over X) : Coordinates P f T ≃ Shrink.{max u v} (Coordinates P f T) :=
  equivShrink _

set_option backward.isDefEq.respectTransparency false in
/-- The small presheaf with the same restriction maps in coordinates. -/
def smallPresheaf : (Over X)ᵒᵖ ⥤ Type (max u v) where
  obj T := Shrink.{max u v} (Coordinates P f T.unop)
  map k := ↾(fun x => shrink P f _ ((presheaf P f).map k ((shrink P f _).symm x)))
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro x
    change shrink P f T.unop ((presheaf P f).map (𝟙 T) ((shrink P f T.unop).symm x)) = x
    rw [(presheaf P f).map_id, types_id_apply, Equiv.apply_symm_apply]
  map_comp {U V W} k l := by
    apply ConcreteCategory.hom_ext
    intro x
    change shrink P f W.unop ((presheaf P f).map (k ≫ l) ((shrink P f U.unop).symm x)) =
      shrink P f W.unop ((presheaf P f).map l ((shrink P f V.unop).symm
        (shrink P f V.unop ((presheaf P f).map k ((shrink P f U.unop).symm x)))))
    rw [Equiv.symm_apply_apply, Functor.map_comp, types_comp_apply]

lemma map_shrink (k : S ⟶ T) (x : Coordinates P f T) :
    (smallPresheaf P f).map k.op (shrink P f T x) = shrink P f S (x.restrict k) := by
  change shrink P f S (((shrink P f T).symm (shrink P f T x)).restrict k) = _
  rw [Equiv.symm_apply_apply]

lemma small_isSheaf : Presheaf.IsSheaf (Scheme.etaleTopology.over X) (smallPresheaf P f) := by
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  exact Presieve.isSheaf_of_nat_equiv (P₁ := presheaf P f) (fun {T} => shrink P f T)
    (fun _ _ k x => (map_shrink P f k x).symm) (isSheaf P f)

end Coordinates

open Coordinates

variable (P f)

set_option backward.isDefEq.respectTransparency false in
/-- The contracted product of `P` with `E` using left multiplication through `f`. -/
def induced : EtaleRightTorsor X E where
  F := smallPresheaf P f
  sheaf := small_isSheaf P f
  act {T} x e := shrink P f T (((shrink P f T).symm x).translate e)
  act_one {T} x := by
    apply (shrink P f T).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Coordinates.ext
    funext S k p
    exact mul_one _
  act_mul {T} x e e' := by
    rw [Equiv.symm_apply_apply]
    apply congrArg (shrink P f T)
    apply Coordinates.ext
    funext S k p
    exact mul_assoc _ _ _
  restrict_act {S T} k x e := by
    obtain ⟨y, rfl⟩ := (shrink P f T).surjective x
    rw [map_shrink, map_shrink, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    apply congrArg (shrink P f S)
    apply Coordinates.ext
    rfl
  simply_transitive {T} x y := by
    obtain ⟨e, he, hu⟩ := ((shrink P f T).symm x).simply_transitive ((shrink P f T).symm y)
    refine ⟨e, (shrink P f T).eq_symm_apply.mp he, fun d hd => ?_⟩
    exact hu d ((shrink P f T).eq_symm_apply.mpr hd)
  locally_nonempty := by
    obtain ⟨𝒰, hp⟩ := P.locally_nonempty
    exact ⟨𝒰, fun i => (hp i).map (fun p => shrink P f _ (ofFrame P f p))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The map `p ↦ [p,1]` exhibited in local coordinates. -/
def unit : ChangeOfGroup P (induced P f) f where
  map :=
    { app := fun T => ↾(fun p => shrink P f T.unop (ofFrame P f p))
      naturality := by
        intro T S k
        apply ConcreteCategory.hom_ext
        intro p
        change shrink P f S.unop (ofFrame P f (P.F.map k p)) =
          (smallPresheaf P f).map k.unop.op (shrink P f T.unop (ofFrame P f p))
        rw [map_shrink]
        apply congrArg (shrink P f S.unop)
        apply Coordinates.ext
        funext U l q
        change LocallyConstant.map f (coord P q (P.F.map l.op (P.F.map k p))) =
          LocallyConstant.map f (coord P q (P.F.map (l ≫ k.unop).op p))
        rw [op_comp, Functor.map_comp, types_comp_apply]
        rfl }
  map_act {T} p d := by
    change shrink P f T (ofFrame P f (P.act p d)) = shrink P f T
      (((shrink P f T).symm (shrink P f T (ofFrame P f p))).translate (LocallyConstant.map f d))
    rw [Equiv.symm_apply_apply]
    apply congrArg (shrink P f T)
    apply Coordinates.ext
    funext S k q
    change LocallyConstant.map f (coord P q (P.F.map k.op (P.act p d))) = _
    rw [P.restrict_act, coord_right]
    exact map_mul (LocallyConstant.mapMonoidHom f) (coord P q (P.F.map k.op p))
      (d.comap k.left.base.hom)

section Factorization

variable {P f} {Q : EtaleRightTorsor X E} {R : EtaleRightTorsor X F} {g : E →* F}
  (a : ChangeOfGroup P Q f) (b : ChangeOfGroup P R (g.comp f))

/-- On a test with frame `p`, send `a(p) e` to `b(p) g(e)`. -/
def localImage (p : P.F.obj (op T)) (q : Q.F.obj (op T)) : R.F.obj (op T) :=
  R.act (b.map.app (op T) p) (LocallyConstant.map g (coord Q (a.map.app (op T) p) q))

lemma localImage_res (k : S ⟶ T) (p : P.F.obj (op T)) (q : Q.F.obj (op T)) :
    R.F.map k.op (localImage a b p q) = localImage a b (P.F.map k.op p) (Q.F.map k.op q) := by
  unfold localImage
  rw [R.restrict_act, a.map.naturality_apply, b.map.naturality_apply, coord_restrict]
  rfl

lemma localImage_change (p : P.F.obj (op T)) (q : Q.F.obj (op T)) (d : LocallyConstant T.left D) :
    localImage a b (P.act p d) q = localImage a b p q := by
  unfold localImage
  rw [a.map_act, coord_left]
  let e := coord Q (a.map.app (op T) p) q
  have h : LocallyConstant.map g ((LocallyConstant.map f d)⁻¹ * e) =
      (LocallyConstant.map (g.comp f) d)⁻¹ * LocallyConstant.map g e := by
    exact (map_mul (LocallyConstant.mapMonoidHom g) (LocallyConstant.map f d)⁻¹ e).trans
      (by rw [map_inv]; rfl)
  rw [h, b.change_frame]

lemma localImage_act (p : P.F.obj (op T)) (q : Q.F.obj (op T)) (e : LocallyConstant T.left E) :
    localImage a b p (Q.act q e) = R.act (localImage a b p q) (LocallyConstant.map g e) := by
  unfold localImage
  rw [coord_right, R.act_mul]
  exact congrArg (R.act _) (map_mul (LocallyConstant.mapMonoidHom g)
    (coord Q (a.map.app (op T) p) q) e)

lemma localImage_map (p : P.F.obj (op T)) :
    localImage a b p (a.map.app (op T) p) = b.map.app (op T) p := by
  unfold localImage
  rw [coord_eq Q (Q.act_one _)]
  exact (congrArg (R.act (b.map.app (op T) p))
    (map_one (LocallyConstant.mapMonoidHom (X := T.left) g))).trans (R.act_one _)

lemma exists_image (q : Q.F.obj (op T)) :
    ∃ r : R.F.obj (op T), ∀ {S : Over X} (k : S ⟶ T) (p : P.F.obj (op S)),
      R.F.map k.op r = localImage a b p (Q.F.map k.op q) := by
  apply descend P R.sheaf (fun k p => localImage a b p (Q.F.map k.op q))
  · intro S U k l p
    rw [localImage_res, op_comp, Functor.map_comp, types_comp_apply]
  · intro S k p d
    exact localImage_change a b p _ d

/-- The unique section with the prescribed local values. -/
def image (q : Q.F.obj (op T)) : R.F.obj (op T) := (exists_image a b q).choose

lemma image_res (k : S ⟶ T) (p : P.F.obj (op S)) (q : Q.F.obj (op T)) :
    R.F.map k.op (image a b q) = localImage a b p (Q.F.map k.op q) :=
  (exists_image a b q).choose_spec k p

/-- The equivariant map induced by the local formula on frames. -/
def factor : ChangeOfGroup Q R g where
  map :=
    { app := fun _ => ↾(image a b)
      naturality := by
        intro T S k
        apply ConcreteCategory.hom_ext
        intro q
        change image a b (Q.F.map k q) = R.F.map k (image a b q)
        apply ext_on_frames P R.sheaf
        intro U l p
        rw [image_res a b l p]
        conv_rhs => rw [← ConcreteCategory.comp_apply, ← R.F.map_comp]
        change _ = R.F.map (l ≫ k.unop).op (image a b q)
        rw [image_res a b _ p, op_comp, Q.F.map_comp, types_comp_apply]
        rfl }
  map_act {T} q e := by
    change image a b (Q.act q e) = R.act (image a b q) (LocallyConstant.map g e)
    apply ext_on_frames P R.sheaf
    intro S k p
    rw [image_res a b k p, R.restrict_act, image_res a b k p, Q.restrict_act, localImage_act]
    rfl

lemma map_factor : a.map ≫ (factor a b).map = b.map := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  change image a b (a.map.app T p) = b.map.app T p
  have h := image_res a b (𝟙 T.unop) p (a.map.app T p)
  rw [op_id, R.F.map_id, Q.F.map_id, types_id_apply, types_id_apply, localImage_map] at h
  exact h

lemma factor_unique (c : ChangeOfGroup Q R g) (hc : a.map ≫ c.map = b.map) :
    c = factor a b := by
  apply ChangeOfGroup.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro q
  change c.map.app T q = image a b q
  apply ext_on_frames P R.sheaf
  intro S k p
  rw [image_res a b k p, ← c.map.naturality_apply]
  obtain ⟨e, he, _⟩ := a.existsUnique_translate p (Q.F.map k.op q)
  have hp : c.map.app (op S) (a.map.app (op S) p) = b.map.app (op S) p :=
    types_congr_hom (NatTrans.congr_app hc (op S)) p
  unfold localImage
  rw [coord_eq Q he, ← he, c.map_act, hp]

end Factorization

end Induction

/-- Extension of structure group exists and has the equivariant universal property. -/
theorem inductionStatement : InductionStatement.{u,v} := by
  intro X D E _ _ P f
  refine ⟨⟨Induction.induced P f, ⟨Induction.unit P f⟩⟩, ?_⟩
  intro Q a F _ R g b
  exact ⟨Induction.factor a b, Induction.map_factor a b, Induction.factor_unique a b⟩

end Langlands.Ngo.EtaleRightTorsor
