import Langlands.GroupScheme.TorsorCartier.Action

/-! # Torsor patching from patching of flat affine schemes -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.FppfTorsor.Cartier

open ArrowDescent (groupPt)
attribute [local instance] affine_tensor flat_tensor

variable {S : Scheme.{u}} {G : GroupScheme S} {U D K T X Y : Over S}
    {P Q : Fiber G U} {i : K ⟶ U} {j : K ⟶ D} {A : Patch G i j}

namespace Chart

variable (L : FppfTorsor G) (C : Chart L.X P)

def iso : P.X ≅ (L.pullback U.hom).X :=
  Over.isoMk C.square.isoPullback C.square.isoPullback_hom_snd

lemma iso_point (a : T ⟶ U) (x : Pt P a) :
    (canonical L U).point a (x ≫ (C.iso L).hom) = C.point a x := by
  apply Over.OverMorphism.ext
  change (x.left ≫ C.square.isoPullback.hom) ≫ Limits.pullback.fst L.X.hom U.hom = x.left ≫ C.p
  rw [Category.assoc, C.square.isoPullback_hom_fst]

lemma iso_smul (h : C.Acts γ[G.X, L.X]) (a : T ⟶ U) (g : T ⟶ G.X) (x : Pt P a) :
    (groupPt G a g • x) ≫ (C.iso L).hom = groupPt G a g • (x ≫ (C.iso L).hom) := by
  apply ((canonical L U).point a).injective
  rw [iso_point, ← act_point, ← act_point, canonical_act, iso_point]
  exact (h a g _).symm

/-- Recover the equivariant identification with the actual restriction of `L`. -/
def component (h : C.Acts γ[G.X, L.X]) : P ⟶ L.pullback U.hom where
  iso := C.iso L
  equivariant := by
    intro V g x
    let a : (Over.map U.hom).obj V ⟶ U := Over.homMk V.hom rfl
    exact (show ∀ b : Over.mk a.left ⟶ ((baseChange U.hom).obj G).X, ∀ y : Pt P a,
      (b • y) ≫ (C.iso L).hom = b • (y ≫ (C.iso L).hom) from fun b y => by
        obtain ⟨l, rfl⟩ := (groupPt G a).surjective b
        exact C.iso_smul L h a l y) g x

@[reassoc] lemma component_fst (h : C.Acts γ[G.X, L.X]) :
    (C.component L h).iso.hom.left ≫ Limits.pullback.fst L.X.hom U.hom = C.p :=
  C.square.isoPullback_hom_fst

end Chart

namespace Model

variable (L : FppfTorsor G) (M : Model L.X A)

/-- The two recovered arrows commute with the transition on the overlap. -/
def comparison (hu : M.first.Acts γ[G.X, L.X]) (hd : M.second.Acts γ[G.X, L.X]) :
    A ⟶ (restrictPatch G i j).obj L where
  f := M.first.component L hu
  g := M.second.component L hd
  comm := by
    apply hom_ext_projection G j (P := L.pullback D.hom)
    apply Limits.pullback.hom_ext
    · let u := M.first.component L hu
      let d := M.second.component L hd
      rw [Category.assoc, Category.assoc]
      change (((reindex G i).map u).iso.hom.left ≫ ((restrictPatch G i j).obj L).e.iso.hom.left) ≫
          projection G j (L.pullback D.hom) ≫ Limits.pullback.fst L.X.hom D.hom =
        (A.e.iso.hom.left ≫ ((reindex G j).map d).iso.hom.left) ≫
          projection G j (L.pullback D.hom) ≫ Limits.pullback.fst L.X.hom D.hom
      rw [Category.assoc, restrictPatch_e_fst, reindex_map_projection_assoc,
        Category.assoc A.e.iso.hom.left, reindex_map_projection_assoc,
        Chart.component_fst, Chart.component_fst, M.comm]
    · have aux {R : Fiber G K} (f : R ⟶ (reindex G j).obj (L.pullback D.hom)) :
          (f.iso.hom.left ≫ projection G j (L.pullback D.hom)) ≫
            (L.pullback D.hom).X.hom = R.X.hom ≫ j.left := by
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ j.left) (Over.w f.iso.hom)
      exact (aux _).trans (aux _).symm

end Model

lemma essSurj (G : GroupScheme S) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] {I : S.IdealSheafData} (c : IsCartierPatch I i j)
    (o : AffineObjects i j) (h : AffineArrows i j) : (restrictPatch G i j).EssSurj := by
  constructor
  intro A
  obtain ⟨X, ha, hf, ⟨M⟩⟩ := model_nonempty o A
  obtain ⟨L⟩ := M.action_nonempty h
  let := L.action
  have hs := M.surjective c
  have hi : IsIso (ModObj.leftSMul G.X X) := L.shear M h
  let B : FppfTorsor G := {
    X := X
    flat := hf
    lfp := lfp_of_shear hi
    surjective := hs
    isIso_leftSMul := hi }
  exact ⟨B, ⟨(asIso (Model.comparison B M L.first L.second)).symm⟩⟩

namespace Chart
variable (C : Chart X P) (B : Chart Y Q) (f : P ⟶ Q)

/-- The operation on points induced by an arrow of local torsors. -/
def transport : LocalMap U X Y where
  eval := C.send B f
  natural := C.send_pre B f

lemma transport_inverse {m : X ⟶ Y} (h : (C.transport B f).Realizes m) :
    AffineArrows.InvertibleOn U m := by
  intro V a y
  obtain ⟨y, rfl⟩ := (B.point a).surjective y
  refine ⟨C.point a (y ≫ f.iso.inv), ?_, ?_⟩
  · dsimp only
    rw [h a]
    change C.send B f a _ = _
    rw [send_point, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro x hx
    obtain ⟨x, rfl⟩ := (C.point a).surjective x
    rw [h a] at hx
    change C.send B f a _ = _ at hx
    rw [send_point] at hx
    rw [← (B.point a).injective hx, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma transport_inj {m : X ⟶ Y} {f g : P ⟶ Q} (hf : (C.transport B f).Realizes m)
    (hg : (C.transport B g).Realizes m) : f = g := by
  let a : (Over.map U.hom).obj P.X ⟶ U := Over.homMk P.X.hom rfl
  let x : Pt P a := 𝟙 P.X
  have he : C.send B f a (C.point a x) = C.send B g a (C.point a x) :=
    (hf a _).symm.trans (hg a _)
  rw [send_point, send_point] at he
  have eq : 𝟙 P.X ≫ f.iso.hom = 𝟙 P.X ≫ g.iso.hom := (B.point a).injective he
  rw [Category.id_comp, Category.id_comp] at eq
  exact Hom.ext (Iso.ext eq)

variable {L R : FppfTorsor G}

lemma realizes_pullback (U : Over S) (k : L ⟶ R) :
    ((canonical L U).transport (canonical R U) ((pullbackFunctor G U.hom).map k)).Realizes
      k.iso.hom := by
  intro V a x
  obtain ⟨x, rfl⟩ := ((canonical L U).point a).surjective x
  change _ = (canonical L U).send (canonical R U) _ a _
  rw [send_point]
  apply Over.OverMorphism.ext
  change (x.left ≫ Limits.pullback.fst L.X.hom U.hom) ≫ k.iso.hom.left =
    (x.left ≫ (k.pullback U.hom).iso.hom.left) ≫ Limits.pullback.fst R.X.hom U.hom
  rw [Category.assoc, Category.assoc]
  exact congrArg (x.left ≫ ·) (Limits.pullback.lift_fst _ _ _).symm

lemma transport_smul {m : L.X ⟶ R.X} {d : L.pullback U.hom ⟶ R.pullback U.hom}
    (h : ((canonical L U).transport (canonical R U) d).Realizes m)
    (a : T ⟶ U) (g : T ⟶ G.X) (x : T ⟶ L.X) : (g • x) ≫ m = g • (x ≫ m) := by
  rw [h a, h a]
  have eq := (canonical L U).send_act (canonical R U) d a g x
  rw [canonical_act, canonical_act] at eq
  exact eq

end Chart

variable (G : GroupScheme S) [IsAffineHom G.X.hom] [Flat G.X.hom]

attribute [local instance] FppfTorsor.affine

lemma full (h : AffineArrows i j) : (restrictPatch G i j).Full := by
  constructor
  intro L R d
  let C := Model.canonical L i j
  let B := Model.canonical R i j
  obtain ⟨m, ⟨hu, hd⟩, _⟩ := (C.first.transport B.first d.f).glue h
    (C.second.transport B.second d.g) (fun a x => C.send_eq B d a x)
  have hi := h.isIso (C.first.transport_inverse B.first d.f hu)
    (C.second.transport_inverse B.second d.g hd)
  have he : (fst G.X L.X • snd G.X L.X) ≫ m = fst G.X L.X • (snd G.X L.X ≫ m) := by
    apply h.ext
    · intro V a z
      rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc z _ m]
      exact Chart.transport_smul (L := L) (R := R) (d := d.f) hu a _ _
    · intro V a z
      rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc z _ m]
      exact Chart.transport_smul (L := L) (R := R) (d := d.g) hd a _ _
  have eq {V : Over S} (g : V ⟶ G.X) (x : V ⟶ L.X) : (g • x) ≫ m = g • (x ≫ m) := by
    have w := congrArg (lift g x ≫ ·) he
    rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc (lift g x) _ m,
      lift_fst, lift_snd] at w
    exact w
  let k : L ⟶ R := ⟨asIso m, eq⟩
  refine ⟨k, Patch.Hom.ext ?_ ?_⟩
  · exact Chart.transport_inj C.first B.first (Chart.realizes_pullback U k) hu
  · exact Chart.transport_inj C.second B.second (Chart.realizes_pullback D k) hd

omit [Flat G.X.hom] in
lemma faithful (h : AffineArrows i j) : (restrictPatch G i j).Faithful := by
  constructor
  intro L R f g e
  apply Hom.ext
  apply Iso.ext
  apply h.ext
  · intro V a x
    have w : (pullbackFunctor G U.hom).map f = (pullbackFunctor G U.hom).map g :=
      congrArg Patch.Hom.f e
    rw [Chart.realizes_pullback U f a, Chart.realizes_pullback U g a, w]
  · intro V a x
    have w : (pullbackFunctor G D.hom).map f = (pullbackFunctor G D.hom).map g :=
      congrArg Patch.Hom.g e
    rw [Chart.realizes_pullback D f a, Chart.realizes_pullback D g a, w]

/-- Patching of affine flat schemes and their maps implies patching of torsors. -/
theorem equivalence [LocallyOfFinitePresentation G.X.hom] {I : S.IdealSheafData}
    (c : IsCartierPatch I i j) (o : AffineObjects i j) (h : AffineArrows i j) :
    (restrictPatch G i j).IsEquivalence where
  faithful := faithful G h
  full := full G h
  essSurj := essSurj G c o h

end Langlands.GroupScheme.FppfTorsor.Cartier
