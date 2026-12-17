import Langlands.Ngo.Hitchin.PointedIrreducible
import Langlands.Ngo.Hitchin.PointedEvaluationProof
import Langlands.Ngo.Hitchin.PointEvaluationProof
import Langlands.AlgebraicGeometry.FreeSectionPullback
import Langlands.AlgebraicGeometry.PullbackFiniteLocalBasisRankProof
import Langlands.AlgebraicGeometry.Picard.FieldLineBundleTrivialityProof
import Langlands.AlgebraicGeometry.Picard.TensorRankOneProof
import Mathlib.AlgebraicGeometry.AffineSpace

/-! # The pointed Hitchin base at a rational mark -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

universe u

namespace Langlands.Ngo.Hitchin

namespace MarkedFibre

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem freeOverField {k : Type u} [Field k]
    {M : (Spec (CommRingCat.of k)).Modules} {n : ℕ} (h : IsLocallyFreeOfRank M n) :
    ∃ J : Type u, Finite J ∧ Nonempty (SheafOfModules.free
      (R := (Spec (CommRingCat.of k)).ringCatSheaf) J ≅ M) := by
  let S := Spec (CommRingCat.of k)
  obtain ⟨q, hq, hn⟩ := h
  have hx : (default : S) ∈ ⨆ i, q.X i :=
    (_root_.Opens.coversTop_iff S q.X).mp q.coversTop ▸
      (show (default : S) ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  let U : S.Opens := q.X i
  have hU : U = ⊤ := top_unique fun x _ => (Subsingleton.elim (default : S) x) ▸ hi
  let := hq.isIso i
  let J := (q.generators i).I
  refine ⟨J, Finite.of_equiv (Fin n) (hn i).some.symm, ?_⟩
  have htriv : Nonempty (SheafOfModules.free (R := U.toScheme.ringCatSheaf) J ≅
      (Scheme.Modules.pullback U.ι).obj M) := by
    exact ⟨SheafOfModules.mapFreeIso (Scheme.Modules.overEquiv U).functor J
      (U.sheafOfModulesEquivOverUnit S.ringCatSheaf).symm ≪≫
      (Scheme.Modules.overEquiv U).functor.mapIso (asIso (q.generators i).π) ≪≫
      (Scheme.Modules.overFunctorEquiv U).app M ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M⟩
  rw [hU] at htriv
  obtain ⟨e⟩ := htriv
  exact ⟨globalFreePullbackIso S.topIso.inv e ≪≫
    (Scheme.Modules.pullbackComp S.topIso.inv (⊤ : S.Opens).ι).app M ≪≫
    (Scheme.Modules.pullbackCongr S.toIso_inv_ι).app M ≪≫ (Scheme.Modules.pullbackId S).app M⟩

private theorem freeAtMark {k : Type u} [Field k] {Y : Scheme.{u}}
    (x : Spec (CommRingCat.of k) ⟶ Y) {M : Y.Modules} {n : ℕ}
    (h : IsLocallyFreeOfRank M n) (D : LineBundle Y) (w : ℕ) :
    ∃ J : Type u, Finite J ∧ Nonempty (SheafOfModules.free
      (R := (Spec (CommRingCat.of k)).ringCatSheaf) J ≅
        (Scheme.Modules.pullback x).obj (tensorObj M (tensorPow D.obj w))) := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := freeOverField ((pullbackFiniteLocalBasisRank _ _ x M).2 n h)
  let L := tensorPow D.obj w
  obtain ⟨l⟩ := fieldLineBundleTriviality k
    ⟨(Scheme.Modules.pullback x).obj L, (tensorPow_isLocallyFreeRankOne Y D w).pullback x⟩
  let := pullbackTensorComparisonIsIso x
  exact ⟨J, hJ, ⟨e ≪≫ (tensorRightUnitor _).symm ≪≫
    (tensorFunctor _).mapIso ((Iso.refl _).prod l.symm) ≪≫
    ((asIso (pullbackTensorComparison x)).app (M, L)).symm⟩⟩

variable {Y B : Scheme.{u}} {S S' : Over Y}

private theorem basisOfMap {M : Y.Modules} {J : Type u} [Fintype J]
    (e : SheafOfModules.free (R := S.left.ringCatSheaf) J ≅
      (Scheme.Modules.pullback S.hom).obj M) (g : S' ⟶ S) :
    ∃ b : Module.Basis J Γ(S'.left, ⊤) (PulledSection M S'),
      ∀ j, b j = PulledSection.map M g (globalSectionBasis e ⊤ j) := by
  let c := (Scheme.Modules.pullbackComp g.left S.hom).app M ≪≫
    (Scheme.Modules.pullbackCongr (Over.w g)).app M
  refine ⟨globalSectionBasis (globalFreePullbackIso g.left e ≪≫ c) ⊤, fun j => ?_⟩
  let N := (Scheme.Modules.pullback S.hom).obj M
  change _ = c.hom.app ⊤ (sectionPullbackLE g.left N (U := ⊤) (V := ⊤) _
    (globalSectionBasis e ⊤ j))
  have h : sectionPullbackLE g.left N (U := ⊤) (V := ⊤) (by simp)
      (globalSectionBasis e ⊤ j) = globalSectionBasis (globalFreePullbackIso g.left e) ⊤ j :=
    (sectionPullbackLE_self g.left N ⊤ _).trans (sectionPullback_globalSectionBasis g.left e ⊤ j)
  rw [h, globalSectionBasis_apply, globalSectionBasis_apply]
  rfl

private theorem mapCoordinates {M : Y.Modules} {J : Type u} [Fintype J]
    (g : S' ⟶ S) (b : Module.Basis J Γ(S.left, ⊤) (PulledSection M S))
    (b' : Module.Basis J Γ(S'.left, ⊤) (PulledSection M S'))
    (h : ∀ j, PulledSection.map M g (b j) = b' j) (s : PulledSection M S) (j : J) :
    b'.equivFun (PulledSection.map M g s) j = g.left.appTop (b.equivFun s j) := by
  classical
  let F : PulledSection M S →ₛₗ[g.left.appTop.hom] PulledSection M S' :=
    { toFun := PulledSection.map M g
      map_add' := by intros; simp only [PulledSection.map, sectionPullbackLE_add, map_add]
      map_smul' := by
        intro r m
        rw [PulledSection.map, sectionPullbackLE_smul, Scheme.Modules.Hom.app_smul]
        exact congrArg (fun a : Γ(S'.left, ⊤) => a • PulledSection.map M g m)
          (congrArg (fun f : Γ(S.left, ⊤) ⟶ Γ(S'.left, ⊤) => f r) g.left.appLE_eq_app) }
  exact Langlands.Shimura.HodgeDeterminant.repr_semilinear_basis _ F b b' h s j

variable {I : Type u} {E : I → Y.Modules} {T : Over Y}

private theorem mapMap (L : LinearStructure T E) {S'' : Over Y} (g : S' ⟶ S) (f : S'' ⟶ S')
    (i : I) (s : PulledSection (E i) S) :
    PulledSection.map (E i) f (PulledSection.map (E i) g s) =
      PulledSection.map (E i) (f ≫ g) s := by
  classical
  let t : ∀ i, PulledSection (E i) S := Function.update (fun _ => 0) i s
  let y := (L.equiv S).symm t
  have hy : L.equiv S y i = s := by simp [y, t]
  rw [← hy, ← L.natural, ← L.natural, ← L.natural, Category.assoc]

/-- A frame on the base change along `x` gives coordinates on all tests over `B`. -/
private theorem fibreCoordinates (L : LinearStructure T E) (x : B ⟶ Y)
    {J : I → Type u} [∀ i, Fintype (J i)]
    (e : ∀ i, SheafOfModules.free (R := B.ringCatSheaf) (J i) ≅
      (Scheme.Modules.pullback x).obj (E i)) :
    ∃ c : ∀ Z : Over B, (Z ⟶ (Over.pullback x).obj T) ≃ ((Σ i, J i) → Γ(Z.left, ⊤)),
      ∀ {Z W : Over B} (g : W ⟶ Z) (y : Z ⟶ (Over.pullback x).obj T) (j : Σ i, J i),
        c W (g ≫ y) j = g.left.appTop (c Z y j) := by
  classical
  let p (Z : Over B) : (Over.map x).obj Z ⟶ Over.mk x := Over.homMk Z.hom rfl
  choose b hb using fun (Z : Over B) (i : I) =>
    basisOfMap (M := E i) (S := Over.mk x) (e i) (p Z)
  let a := Over.mapPullbackAdj x
  refine ⟨fun Z => (a.homEquiv Z T).symm.trans ((L.equiv _).trans
    ((Equiv.piCongrRight fun i => (b Z i).equivFun.toEquiv).trans
      (Equiv.piCurry (β := J) (fun _ _ => Γ(Z.left, ⊤))).symm)), ?_⟩
  rintro Z W g y ⟨i, j⟩
  change (b W i).equivFun (L.equiv _ ((a.homEquiv W T).symm (g ≫ y)) i) j =
    g.left.appTop ((b Z i).equivFun (L.equiv _ ((a.homEquiv Z T).symm y) i) j)
  rw [a.homEquiv_naturality_left_symm, L.natural]
  refine mapCoordinates ((Over.map x).map g) (b Z i) (b W i) ?_ _ j
  intro l
  have h : (Over.map x).map g ≫ p Z = p W := Over.OverMorphism.ext (Over.w g)
  rw [hb, hb, mapMap L, h]

/-- The two inverse morphisms are obtained from the two universal points. -/
private theorem affineIso (P : Over B) {K : Type u}
    (c : ∀ Z : Over B, (Z ⟶ P) ≃ (K → Γ(Z.left, ⊤)))
    (hc : ∀ {Z W : Over B} (g : W ⟶ Z) (y : Z ⟶ P) (j : K),
      c W (g ≫ y) j = g.left.appTop (c Z y j)) :
    Nonempty (P ≅ Over.mk (𝔸(K; B) ↘ B)) := by
  let A := Over.mk (𝔸(K; B) ↘ B)
  let f : P ⟶ A := Over.homMk (AffineSpace.homOfVector P.hom (c P (𝟙 P)))
    (AffineSpace.homOfVector_over _ _)
  let g : A ⟶ P := (c A).symm (AffineSpace.coord B)
  have hf (j : K) : f.left.appTop (AffineSpace.coord B j) = c P (𝟙 P) j :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hg : c A g = AffineSpace.coord B := (c A).apply_symm_apply _
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply (c P).injective
    funext j
    rw [hc, hg, hf]
  · apply Over.OverMorphism.ext
    refine AffineSpace.hom_ext ((Over.w (g ≫ f)).trans (Over.w (𝟙 A)).symm) ?_
    intro j
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Over.id_left,
      Scheme.Hom.id_appTop]
    change g.left.appTop (f.left.appTop (AffineSpace.coord B j)) = AffineSpace.coord B j
    rw [hf, ← hc, Category.comp_id, hg]

/-- A fibre of a split presentation over a field is a finite-dimensional affine space.
The choice of coordinates need only be made over the field. -/
theorem exists_affineSpaceIso {k : Type u} [Field k] {D : LineBundle Y}
    (hT : HasSplitPresentation D T) (x : Spec (CommRingCat.of k) ⟶ Y) :
    ∃ K : Type u, Finite K ∧ Nonempty ((Over.pullback x).obj T ≅
      Over.mk (𝔸(K; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))) := by
  classical
  obtain ⟨I, hI, E, r, w, hE, -, -, ⟨L⟩⟩ := hT
  choose J hJ e using fun i => freeAtMark x (hE i) D (w i)
  let : ∀ i, Fintype (J i) := fun i => Fintype.ofFinite _
  obtain ⟨c, hc⟩ := fibreCoordinates L x (J := J) (fun i => (e i).some)
  exact ⟨Σ i, J i, inferInstance, affineIso _ c hc⟩

/-- Any coefficient scheme with the given split presentation has smooth,
geometrically irreducible fibre at the mark. -/
theorem geometry {k : Type u} [Field k] {D : LineBundle Y}
    (hT : HasSplitPresentation D T) (x : Spec (CommRingCat.of k) ⟶ Y) :
    Smooth ((Over.pullback x).obj T).hom ∧ GeometricallyIrreducible ((Over.pullback x).obj T).hom := by
  obtain ⟨K, hK, ⟨a⟩⟩ := exists_affineSpaceIso hT x
  let a' := (Over.forget _).mapIso a
  let S := Spec (CommRingCat.of k)
  let p := 𝔸(K; S) ↘ S
  have h : a'.hom ≫ p = ((Over.pullback x).obj T).hom := Over.w a.hom
  rw [← h]
  constructor <;> infer_instance

end MarkedFibre

/-- Lift a regular characteristic over the mark to the toral scheme by two
surjective base changes. This works over a general ground scheme. -/
theorem regularToralFibre_surjective {B : Scheme.{u}} (X : Over B) {T C : Over X.left}
    (π : T ⟶ C) (hπ : Surjective π.left) (rs : C.left.Opens)
    (hrs : Surjective (rs.ι ≫ C.hom)) (x : Over.mk (𝟙 B) ⟶ X) :
    Surjective ((regularToralFibre X rs π x).ι ≫ ((Over.pullback x.left).obj T).hom) := by
  let a := pullback.fst (rs.ι ≫ C.hom) x.left
  let b := pullback.snd (rs.ι ≫ C.hom) x.left
  let t := pullback.fst π.left (a ≫ rs.ι)
  let p := pullback.snd π.left (a ≫ rs.ι)
  have hc : t ≫ π.left = p ≫ a ≫ rs.ι := pullback.condition
  have ht : t ≫ T.hom = (p ≫ b) ≫ x.left := by
    rw [← Over.w π, ← Category.assoc, hc, Category.assoc, Category.assoc,
      show a ≫ rs.ι ≫ C.hom = b ≫ x.left from pullback.condition, Category.assoc]
  let f := pullback.lift t (p ≫ b) ht
  have hf : f ≫ pullback.fst T.hom x.left ≫ π.left = p ≫ a ≫ rs.ι := by
    rw [← Category.assoc, pullback.lift_fst, hc]
  have hb : f ≫ pullback.snd T.hom x.left = p ≫ b := pullback.lift_snd _ _ _
  constructor
  intro y
  obtain ⟨z, hz⟩ := (p ≫ b).surjective y
  have hz' : f z ∈ regularToralFibre X rs π x := by
    change (pullback.fst T.hom x.left ≫ π.left) (f z) ∈ rs
    rw [← Scheme.Hom.comp_apply, hf]
    exact (a (p z)).property
  refine ⟨⟨f z, hz'⟩, ?_⟩
  change (f ≫ pullback.snd T.hom x.left) z = y
  rwa [hb]

/-- The pointed Hitchin base is smooth and geometrically irreducible (Lemma 5.3.2). -/
theorem pointedIrreducible : PointedIrreducibleStatement.{u} := by
  intro k _ X _ _ _ D hD T C hT hC π hπ rs hrs A e x hx
  obtain ⟨g, -, -, h⟩ := pointedEvaluation X A T C π rs (evaluation X e) (Over.homMk x hx)
  obtain ⟨hs, -, hi⟩ := pointEvaluation_proof k X D hD C hC A e x hx
  obtain ⟨ht, hir⟩ := MarkedFibre.geometry hT x
  rw [evaluateAtMark_left] at h
  exact (h hs hi).2.2 ht hir (regularToralFibre_surjective X π hπ rs hrs _)

end Langlands.Ngo.Hitchin
