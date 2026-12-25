import Langlands.Ngo.Counting.SpringerOrbitTransport
import Langlands.Ngo.Counting.LoopProjectionProof
import Langlands.GroupScheme.Torus.LatticeGalois

/-! # Descent of the affine Springer condition to the original action -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.FppfTorsor.TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting
universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {S T : Scheme.{u}} {G : GroupScheme S} {V : Over S} (α : SchemeAction G V)
  (x : 𝟙_ (Over S) ⟶ V)

private lemma extends_iff {Y D : Over S} (i : Y ⟶ D) (g : Y ⟶ G.X) :
    ExtendsTranslate α x i g.left ↔ ∃ y : D ⟶ V, i ≫ y = α.act g (toUnit Y ≫ x) := by
  constructor
  · rintro ⟨h, y, hh, hy⟩
    exact ⟨y, (Over.OverMorphism.ext hh : h = g) ▸ hy⟩
  rintro ⟨y, hy⟩
  exact ⟨g, y, rfl, hy⟩

/-- Pull back an extending point along a commutative square of punctures. -/
theorem ExtendsTranslate.pull {Y D Y' D' : Over S} {i : Y ⟶ D} {i' : Y' ⟶ D'}
    (d : D' ⟶ D) (u : Y' ⟶ Y) (h : i' ≫ d = u ≫ i) {g : Y.left ⟶ G.X.left}
    (he : ExtendsTranslate α x i g) : ExtendsTranslate α x i' (u.left ≫ g) := by
  obtain ⟨k, y, rfl, hy⟩ := he
  refine ⟨u ≫ k, d ≫ y, rfl, ?_⟩
  rw [← Category.assoc, h, Category.assoc, hy, α.naturality, ← Category.assoc u (toUnit _)]
  exact congrArg (fun t => α.act (u ≫ k) (t ≫ x)) (Subsingleton.elim _ _)

private lemma point_precomp {Z : Over S} (a : T ⟶ S) {Y D : Over T} (i : Y ⟶ D)
    (y : D ⟶ (Over.pullback a).obj Z) :
    point a Z Y (i ≫ y) = (Over.map a).map i ≫ point a Z D y :=
  (Over.mapPullbackAdj a).homEquiv_naturality_left_symm _ _

set_option maxHeartbeats 1200000 in
private lemma descent {K : Type u} [Field K] (a : T ⟶ S)
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ T) (U : V.left.Opens)
    {A : CommAlgCat (CommRingCat.of K)}
    (g : (loop (k := CommRingCat.of K) ((baseChange b).obj ((baseChange a).obj G))).obj A) :
    (springerFromModel α x a b U).IntegralOrbit g ↔
      ExtendsTranslate α x ((Over.map a).map ((Over.map b).map (puncture A)))
        ((g⁻¹ : puncturedSpec A ⟶ _).left ≫ pullback.fst ((baseChange a).obj G).X.hom b ≫
          pullback.fst G.X.hom a) := by
  let := α
  let V' := (Over.pullback a).obj V
  let H := (baseChange a).obj G
  let β : SchemeAction H V' := action a G V
  let z := (point a V (Over.mk b)).symm (toUnit _ ≫ x)
  let W := pullback.fst V.hom a ⁻¹ᵁ U
  let B := SpringerDatum.specialize (k := CommRingCat.of K) β b z W
  let Y := puncturedSpec A
  let i := puncture A
  let pr (Z : Over (Spec (CommRingCat.of (PowerSeries K)))) :=
    (point b V' Z).trans (point a V ((Over.map b).obj Z))
  let h : Y ⟶ ((baseChange b).obj ((baseChange a).obj G)).X := g⁻¹
  let k := point a G.X _ (point b H.X Y h)
  have hk : k.left = h.left ≫ pullback.fst H.X.hom b ≫ pullback.fst G.X.hom a := by
    change (h.left ≫ pullback.fst H.X.hom b) ≫ pullback.fst G.X.hom a = _
    rw [Category.assoc]
  have hγ : point b V' Y (toUnit Y ≫ B.gamma) =
      ActionStabilizer.basePoint (Z := Over.mk b) Y ≫ z :=
    SpringerDatum.point_specialize (k := CommRingCat.of K) β z W
  have hz : point a V _ (point b V' Y (toUnit Y ≫ B.gamma)) = toUnit _ ≫ x := by
    rw [hγ, point_precomp]
    dsimp only [z]
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    exact congrArg (· ≫ x) (Subsingleton.elim _ _)
  let := B.action
  have he (y : discSpec A ⟶ B.V) : i ≫ y = h • (toUnit Y ≫ B.gamma) ↔
      (Over.map a).map ((Over.map b).map i) ≫ pr _ y = α.act k (toUnit _ ≫ x) := by
    have ha : point b V' Y (h • (toUnit Y ≫ B.gamma)) =
        β.act (point b H.X Y h) (point b V' Y (toUnit Y ≫ B.gamma)) :=
      point_smul b H V' h (toUnit Y ≫ B.gamma)
    rw [← (pr Y).injective.eq_iff]
    dsimp only [pr, Equiv.trans_apply]
    rw [point_precomp, point_precomp, ha]
    have ha' : point a V _ (β.act (point b H.X Y h) (point b V' Y (toUnit Y ≫ B.gamma))) =
        α.act k (point a V _ (point b V' Y (toUnit Y ≫ B.gamma))) :=
      point_smul a G V (point b H.X Y h) (point b V' Y (toUnit Y ≫ B.gamma))
    rw [ha', hz]
  rw [← hk, extends_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨pr _ y, (he y).mp hy⟩
  rintro ⟨y, hy⟩
  obtain ⟨w, rfl⟩ := (pr (discSpec A)).surjective y
  exact ⟨w, (he w).mpr hy⟩

private lemma changeDisc {Y D Y' D' : Over S} (i : Y ⟶ D) (i' : Y' ⟶ D')
    (d : D'.left ≅ D.left) (u : Y'.left ≅ Y.left)
    (hd : d.hom ≫ D.hom = D'.hom) (hi : i'.left ≫ d.hom = u.hom ≫ i.left)
    (g : Y.left ⟶ G.X.left) :
    ExtendsTranslate α x i' (u.hom ≫ g) ↔ ExtendsTranslate α x i g := by
  let e := Over.isoMk d hd
  have hu : u.hom ≫ Y.hom = Y'.hom := by
    rw [← Over.w i, ← Category.assoc, ← hi, Category.assoc, hd, Over.w]
  let f := Over.isoMk u hu
  have hc : i' ≫ e.hom = f.hom ≫ i := Over.OverMorphism.ext hi
  refine ⟨fun h => ?_, ExtendsTranslate.pull α x e.hom f.hom hc⟩
  have hc' : i ≫ e.inv = f.inv ≫ i' := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ht := ExtendsTranslate.pull α x e.inv f.inv hc' h
  change ExtendsTranslate α x i (u.inv ≫ u.hom ≫ g) at ht
  rwa [Iso.inv_hom_id_assoc] at ht

set_option maxHeartbeats 1000000 in
private lemma disc_iff {K : Type u} [Field K] (a : T ⟶ S)
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ T) [IsIso b]
    (j : Spec (CommRingCat.of (LaurentSeries K)) ⟶ T)
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b = j)
    (g : Spec (CommRingCat.of (LaurentSeries K)) ⟶ G.X.left) :
    let A : CommAlgCat (CommRingCat.of K) := CommAlgCat.of K K
    ExtendsTranslate α x ((Over.map a).map ((Over.map b).map (puncture A))) g ↔
      ExtendsTranslate α x (modelPuncture a j) g := by
  intro A
  have hd : (discSpec A).hom = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K K))) = 𝟙 _
    have h : PowerSeries.map (algebraMap K K) = RingHom.id (PowerSeries K) := by ext f n; rfl
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
  let i := (Over.map a).map ((Over.map b).map (puncture A))
  have hc : b ≫ a = ((Over.map a).obj ((Over.map b).obj (discSpec A))).hom := by
    change b ≫ a = ((discSpec A).hom ≫ b) ≫ a
    rw [hd, Category.id_comp]
  have he : i.left ≫ b = 𝟙 _ ≫ j := by rw [Category.id_comp]; exact hb
  have h := changeDisc α x (modelPuncture a j) i (asIso b) (Iso.refl _) hc he g
  rw [Iso.refl_hom, Category.id_comp] at h
  exact h

end

section
variable (R F A E : Type u) [CommRing R] [Field F] [Algebra R F] [CommRing A]
  [Field E] [Algebra R A] [Algebra A E] [IsFractionRing A E] [Algebra F E] [Algebra R E]
  [IsScalarTower R A E] [IsScalarTower R F E]

private lemma restrictCoeff (τ : E ≃ₐ[F] E)
    (hτ : ∀ z, τ z ∈ Set.range (algebraMap A E) ↔ z ∈ Set.range (algebraMap A E)) :
    ∃ d : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of A),
      d ≫ Spec.algebraMap R A = Spec.algebraMap R A ∧
      Spec.algebraMap A E ≫ d = Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.algebraMap A E := by
  choose t ht using fun x : A => (hτ (algebraMap A E x)).mpr ⟨x, rfl⟩
  have inj := IsFractionRing.injective A E
  let f : A →+* A := {
    toFun := t
    map_zero' := inj (by rw [ht, map_zero, map_zero])
    map_one' := inj (by rw [ht, map_one, map_one])
    map_add' := fun x y => inj (by rw [ht, map_add, map_add, map_add, ht, ht])
    map_mul' := fun x y => inj (by rw [ht, map_mul, map_mul, map_mul, ht, ht]) }
  have hf : f.comp (algebraMap R A) = algebraMap R A := by
    ext r
    apply inj
    change algebraMap A E (t (algebraMap R A r)) = _
    rw [ht, ← IsScalarTower.algebraMap_apply R A E, IsScalarTower.algebraMap_apply R F E,
      τ.commutes]
  have hf' : (algebraMap A E).comp f = τ.toRingHom.comp (algebraMap A E) := RingHom.ext ht
  refine ⟨Spec.map (CommRingCat.ofHom f), ?_, ?_⟩
  · change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg (fun h : R →+* A => Spec.map (CommRingCat.ofHom h)) hf
  · change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun h : A →+* E => Spec.map (CommRingCat.ofHom h)) hf'

variable {G : GroupScheme (Spec (CommRingCat.of R))} {V : Over (Spec (CommRingCat.of R))}
  (α : SchemeAction G V) (x : 𝟙_ _ ⟶ V)

private lemma extendsConjugate (τ : E ≃ₐ[F] E)
    (hτ : ∀ z, τ z ∈ Set.range (algebraMap A E) ↔ z ∈ Set.range (algebraMap A E))
    (g : Spec (CommRingCat.of E) ⟶ G.X.left) :
    let i := modelPuncture (Spec.algebraMap R A) (Spec.algebraMap A E)
    ExtendsTranslate α x i g → ExtendsTranslate α x i (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ g) := by
  intro i h
  obtain ⟨d, hd, he⟩ := restrictCoeff R F A E τ hτ
  let δ : Over.mk (Spec.algebraMap R A) ⟶ Over.mk (Spec.algebraMap R A) := Over.homMk d hd
  let a := Spec.algebraMap R A
  let j := Spec.algebraMap A E
  let u : Over.mk (j ≫ a) ⟶ Over.mk (j ≫ a) := Over.homMk (Spec.map (CommRingCat.ofHom τ.toRingHom)) (by
    change _ ≫ j ≫ a = j ≫ a
    rw [← Category.assoc, ← he, Category.assoc, hd])
  exact ExtendsTranslate.pull α x (i := i) (i' := i) δ u (Over.OverMorphism.ext he) h

end

set_option maxHeartbeats 3000000 in
/-- Read the extension condition on the original action and pull a witness
back along the integral restriction of the coefficient automorphism. -/
theorem springerOrbitTransport : SpringerOrbitTransportStatement.{u} := by
  intro R F A K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G N b _ hb V α x U E B a D P project
  obtain ⟨hp, hc⟩ := loopProjection R F A K G N b hb
  let i := modelPuncture a (Spec.algebraMap A E)
  have test (g) : P g ↔ ExtendsTranslate α x i (project g⁻¹) := by
    refine (descent α x a b U (A := CommAlgCat.of K K) (rationalLoopEquiv B g)).trans ?_
    let r := fun l : (loop (k := CommRingCat.of K) B.group).obj (CommAlgCat.of K K) =>
      l.left ≫ pullback.fst (N.baseChange A E).group.X.hom b ≫ pullback.fst N.group.X.hom a
    have hr : r ((rationalLoopEquiv B g)⁻¹) = project g⁻¹ :=
      (congrArg r (map_inv (rationalLoopEquiv B) g).symm).trans (hp g⁻¹)
    exact (disc_iff α x a b (Spec.algebraMap A E) hb (r ((rationalLoopEquiv B g)⁻¹))).trans
      (iff_of_eq (congrArg (ExtendsTranslate α x i) hr))
  refine ⟨test, ?_⟩
  intro τ hτ g
  have hproj (z) : project (rationalConjugate F E G τ z) =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ project z :=
    (hp _).symm.trans ((hc τ z).trans (congrArg (_ ≫ ·) (hp z)))
  rw [test, test, ← map_inv, hproj]
  refine ⟨?_, extendsConjugate R F A E α x τ hτ _⟩
  intro h
  have hs (z) : τ⁻¹ z ∈ Set.range (algebraMap A E) ↔ z ∈ Set.range (algebraMap A E) := by
    change τ.symm z ∈ _ ↔ _
    rw [← hτ (τ.symm z), τ.apply_symm_apply]
  have he := extendsConjugate R F A E α x τ⁻¹ hs _ h
  let l : Spec (CommRingCat.of E) ⟶ N.group.X.left := project g⁻¹
  change ExtendsTranslate α x i (galoisBaseMap F E τ⁻¹ ≫ galoisBaseMap F E τ ≫ l) at he
  rw [← Category.assoc, ← galoisBaseMap_mul, inv_mul_cancel, galoisBaseMap_one] at he
  exact (congrArg (fun t : Spec (CommRingCat.of E) ⟶ N.group.X.left =>
    ExtendsTranslate α x i t) (Category.id_comp l)).mp he

end Langlands.Ngo.Counting
