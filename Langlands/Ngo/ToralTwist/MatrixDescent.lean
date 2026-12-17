import Langlands.GroupScheme.RelativeUnipotent.LinearModuleChartDescent
import Langlands.GroupScheme.RelativeUnipotent.FreeBundleMatrices
import Langlands.AlgebraicGeometry.Modules.FixedRankLocalBases
import Langlands.AlgebraicGeometry.Modules.LinearStructure

/-! # Matrix cocycles and bases on the descended module -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.SchemeModule Langlands.Scheme.Modules
open Langlands.Scheme.Modules.LineBundleFlatDescent
open Langlands.GroupScheme.RelativeUnipotent Langlands.GroupScheme.RelativeUnipotent.FreeBundleMatrices
open Langlands.AlgebraicGeometry.Modules
open scoped Matrix TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

namespace Langlands.Ngo.GradeDescent

variable {S X U V : Scheme.{u}} {n : ℕ} {p : X ⟶ S}

/-- The matrices act on columns, taking coordinates in the first lift to coordinates
in the second lift. -/
structure Cocycle (p : X ⟶ S) (n : ℕ) where
  mat {U : Scheme.{u}} (a b : U ⟶ X) : a ≫ p = b ≫ p → GL (Fin n) Γ(U, ⊤)
  nat {U V : Scheme.{u}} (k : V ⟶ U) (a b : U ⟶ X) (h : a ≫ p = b ≫ p)
    (h' : (k ≫ a) ≫ p = (k ≫ b) ≫ p) :
    mat (k ≫ a) (k ≫ b) h' = Matrix.GeneralLinearGroup.map k.appTop.hom (mat a b h)
  coc {U : Scheme.{u}} (a b c : U ⟶ X) (h : a ≫ p = b ≫ p) (h' : b ≫ p = c ≫ p) :
    mat b c h' * mat a b h = mat a c (h.trans h')

namespace Cocycle

variable (C : Cocycle p n)

abbrev std (a : U ⟶ X) (n : ℕ) := freePullbackIso a (ULift.{u} (Fin n))

lemma std_inv (a : U ⟶ X) (n : ℕ) (i : Fin n) :
    (std a n).inv.app ⊤ (generator U n i) = freeBundleBasis n (Over.mk a) i := by
  simp [freeBundleBasis, std, generator]
  rfl

/-- The actual change of basis on the overlap. -/
def transition (a b : U ⟶ X) (h : a ≫ p = b ≫ p) :
    (Scheme.Modules.pullback a).obj (freeBundle X n) ≅
      (Scheme.Modules.pullback b).obj (freeBundle X n) :=
  std a n ≪≫ isoOfMatrices (C.mat a b h).val (C.mat a b h).inv
    (C.mat a b h).inv_val (C.mat a b h).val_inv ≪≫ (std b n).symm

lemma transition_basis (a b : U ⟶ X) (h : a ≫ p = b ≫ p) (i : Fin n) :
    (C.transition a b h).hom.app ⊤ (freeBundleBasis n (Over.mk a) i) =
      ∑ j, (C.mat a b h).val j i • freeBundleBasis n (Over.mk b) j := by
  rw [← std_inv]
  change ((std a n).inv ≫ (C.transition a b h).hom).app ⊤ (generator U n i) = _
  simp only [transition, Iso.trans_hom, Iso.inv_hom_id_assoc, Iso.symm_hom, isoOfMatrices,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, homOfMatrix_generator,
    map_sum, Scheme.Modules.Hom.app_smul, std_inv]

lemma transition_coords (a b : U ⟶ X) (h : a ≫ p = b ≫ p) (v : Fin n → Γ(U, ⊤)) :
    (C.transition a b h).hom.app ⊤ (freeBundleSectionEquiv n (Over.mk a) v) =
      freeBundleSectionEquiv n (Over.mk b) ((C.mat a b h).val *ᵥ v) := by
  rw [freeBundleSectionEquiv_apply, freeBundleSectionEquiv_apply, map_sum]
  simp_rw [Scheme.Modules.Hom.app_smul, transition_basis, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

lemma transition_nat (k : V ⟶ U) (a b : U ⟶ X) (h : a ≫ p = b ≫ p)
    (h' : (k ≫ a) ≫ p = (k ≫ b) ≫ p) :
    (C.transition (k ≫ a) (k ≫ b) h').hom =
      (Scheme.Modules.pullbackComp k a).inv.app (freeBundle X n) ≫
        (Scheme.Modules.pullback k).map (C.transition a b h).hom ≫
          (Scheme.Modules.pullbackComp k b).hom.app (freeBundle X n) := by
  let F := freeBundle X n
  have base (c : U ⟶ X) (i : Fin n) :
      ((Scheme.Modules.pullbackComp k c).hom.app F).app ⊤
          (pullbackSection k _ (freeBundleBasis n (Over.mk c) i)) =
        freeBundleBasis n (Over.mk (k ≫ c)) i := by
    rw [freeBundleBasis_apply, freeBundleBasis_apply]
    exact compIso_hom_pullbackSection k c _ rfl F _
  let e : freeBundle V n ≅ (Scheme.Modules.pullback (k ≫ a)).obj F := (std (k ≫ a) n).symm
  apply (cancel_epi e.hom).mp
  apply FreeBundleMatrices.hom_ext
  intro i
  have he : e.hom.app ⊤ (generator V n i) = freeBundleBasis n (Over.mk (k ≫ a)) i :=
    std_inv _ _ _
  have hi : ((Scheme.Modules.pullbackComp k a).inv.app F).app ⊤
        (freeBundleBasis n (Over.mk (k ≫ a)) i) =
          pullbackSection k ((Scheme.Modules.pullback a).obj F) (freeBundleBasis n (Over.mk a) i) := by
    rw [← base, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      Iso.hom_inv_id_app, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, he, transition_basis, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, hi, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  refine Eq.trans ?_ (congrArg (fun x => ((Scheme.Modules.pullbackComp k b).hom.app F).app ⊤ x)
    (pullbackSection_naturality k (C.transition a b h).hom (freeBundleBasis n (Over.mk a) i)))
  rw [transition_basis, C.nat k a b h h']
  let z : Over.mk (k ≫ b) ⟶ Over.mk b := Over.homMk k rfl
  have hcol := freeBundleSectionEquiv_natural n z (fun j => (C.mat a b h).val j i)
  rw [freeBundleSectionEquiv_apply, freeBundleSectionEquiv_apply] at hcol
  unfold RelativeUnipotent.sectionPullback at hcol
  change _ = ((compIso k b (k ≫ b) rfl F).hom).app ⊤ _ at hcol
  rw [compIso_rfl] at hcol
  exact hcol

/-- Descent datum of a matrix cocycle on the free sheaf. -/
def datum : Datum p (freeBundle X n) where
  θ _ := C.transition
  nat _ _ := C.transition_nat
  coc _ a b c h h' _ := by
    have hmul := congrArg Units.val (C.coc a b c h h')
    simp only [Units.val_mul] at hmul
    simp only [transition, Iso.trans_hom, Iso.symm_hom, isoOfMatrices, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← Category.assoc (homOfMatrix _) (homOfMatrix _), homOfMatrix_comp, hmul]

open LinearModuleCharts

lemma effective [IsAffineHom p] [Flat p] [Surjective p] :
    ∃ M : S.Modules, M.IsQuasicoherent ∧ Nonempty (Str C.datum (𝟙 S) M) := by
  have : (freeBundle X n).IsQuasicoherent := by
    obtain ⟨q, hq, _⟩ := isFiniteLocallyFree_freeBundle X n
    let := hq
    exact q.quasiCoherentData.isQuasicoherent
  exact GeometricQuasicoherentDescent.exists_str C.datum (𝟙 S)

variable {C} {M : S.Modules} (Q : Str C.datum (𝟙 S) M)

include Q in
/-- Fixed rank can be checked on the covering scheme, by comparing stalks
under extension of scalars at any point above the given point. -/
lemma rank [Flat p] [LocallyOfFinitePresentation p] [Surjective p] :
    IsLocallyFreeOfRank M n := by
  classical
  have hM := finiteLocallyFree_of_str Q (isFiniteLocallyFree_freeBundle X n)
  have : M.IsFinitePresentation := isFinitePresentation_of_hasFiniteLocalBasis M hM
  apply isLocallyFreeOfRank_of_freeNeighborhoods
  intro y
  obtain ⟨x, rfl⟩ := p.surjective y
  let A := S.presheaf.stalk (p x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (p.stalkMap x).hom.toAlgebra
  have := finitePresentation_stalk M (p x)
  have := flat_stalk_of_hasFiniteLocalBasis M hM (p x)
  have : Module.Free A (stalk M (p x)) := Module.free_of_flat_of_isLocalRing
  let e := (stalkFunctor x).mapIso (GeometricQuasicoherentDescent.pullbackIsoOfStr C.datum Q) ≪≫
    finiteFreeStalkIso X (ULift.{u} (Fin n)) x
  let l : (B ⊗[A] stalk M (p x)) ≃ₗ[B] (ULift.{u} (Fin n) → B) :=
    (StalkPullback.pullbackStalkTensorEquiv p x M).symm.trans e.toLinearEquiv
  have hr : Module.finrank A (stalk M (p x)) = n := by
    calc
      _ = Module.finrank B (B ⊗[A] stalk M (p x)) := Module.finrank_baseChange.symm
      _ = Module.finrank B (ULift.{u} (Fin n) → B) := l.finrank_eq
      _ = _ := by simp
  exact exists_freeNeighborhood_of_stalk_basis M (p x) (ULift.{u} (Fin n))
    ((Module.finBasis A (stalk M (p x))).reindex ((finCongr hr).trans Equiv.ulift.symm))

variable {T W Z : Over S}

lemma map_eq (M : S.Modules) (g : W ⟶ T) (s : PulledSection M T) :
    PulledSection.map M g s = RelativeUnipotent.sectionPullback M g s := by
  unfold PulledSection.map RelativeUnipotent.sectionPullback
  rw [pullbackSection_eq_sectionPullback, sectionPullbackLE_self]
  rfl

lemma map_comp (M : S.Modules) (g : W ⟶ T) (h : Z ⟶ W) (s : PulledSection M T) :
    PulledSection.map M h (PulledSection.map M g s) = PulledSection.map M (h ≫ g) s := by
  rw [map_eq, map_eq, map_eq, RelativeUnipotent.sectionPullback_comp]

lemma map_inj (M : S.Modules) (g : W ⟶ T) [Flat g.left] [Surjective g.left] :
    Function.Injective (PulledSection.map M g) := by
  simp_rw [funext (map_eq M g)]
  exact RelativeUnipotent.sectionPullback_injective M g

lemma map_id (M : S.Modules) (s : PulledSection M T) : PulledSection.map M (𝟙 T) s = s := by
  have : Flat (Over.Hom.left (𝟙 T)) := inferInstanceAs (Flat (𝟙 T.left))
  have : Surjective (Over.Hom.left (𝟙 T)) := inferInstanceAs (Surjective (𝟙 T.left))
  apply map_inj M (𝟙 T)
  rw [map_comp, Category.id_comp]

lemma map_smul (M : S.Modules) (g : W ⟶ T) (r : Γ(T.left, ⊤)) (s : PulledSection M T) :
    PulledSection.map M g (r • s) = g.left.appTop r • PulledSection.map M g s := by
  rw [map_eq, map_eq, AffineSectionCoordinates.sectionPullback_smul]

/-- The free frame on a test endowed with a lift. -/
def frame (a : T ⟶ Over.mk p) : (Scheme.Modules.pullback T.hom).obj M ≅ freeBundle T.left n :=
  chartIso Q T a.left a.w ≪≫ std a.left n

/-- Turn coordinates for the given lift into a section of the descended bundle. -/
def sec (a : T ⟶ Over.mk p) : (Fin n → Γ(T.left, ⊤)) ≃+ PulledSection M T :=
  (freeBundleSectionEquiv n (Over.mk a.left)).trans (sectionIsoEquiv (chartIso Q T a.left a.w).symm)

lemma sec_apply (a : T ⟶ Over.mk p) (v : Fin n → Γ(T.left, ⊤)) :
    sec Q a v = (chartIso Q T a.left a.w).inv.app ⊤ (freeBundleSectionEquiv n (Over.mk a.left) v) := rfl

lemma chart_sec (a : T ⟶ Over.mk p) (v : Fin n → Γ(T.left, ⊤)) :
    (chartIso Q T a.left a.w).hom.app ⊤ (sec Q a v) = freeBundleSectionEquiv n (Over.mk a.left) v := by
  rw [sec_apply, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

lemma sec_natural (g : W ⟶ T) (a : T ⟶ Over.mk p) (v : Fin n → Γ(T.left, ⊤)) :
    PulledSection.map M g (sec Q a v) = sec Q (g ≫ a) (fun i => g.left.appTop (v i)) := by
  apply (ConcreteCategory.bijective_of_isIso ((chartIso Q W (g ≫ a).left (g ≫ a).w).hom.app ⊤)).injective
  rw [chart_sec, map_eq]
  refine (chartIso_sectionPullback Q T W g a.left a.w _).trans ?_
  rw [chart_sec]
  let z : Over.mk (g.left ≫ a.left) ⟶ Over.mk a.left := Over.homMk g.left rfl
  have h := freeBundleSectionEquiv_natural n z v
  change _ = (compIso g.left a.left _ rfl (freeBundle X n)).hom.app ⊤ _ at h
  rw [compIso_rfl] at h
  exact h.symm

lemma sec_change (a b : T ⟶ Over.mk p) (v : Fin n → Γ(T.left, ⊤)) :
    sec Q a v = sec Q b ((C.mat a.left b.left (a.w.trans b.w.symm)).val *ᵥ v) := by
  apply (ConcreteCategory.bijective_of_isIso ((chartIso Q T b.left b.w).hom.app ⊤)).injective
  rw [chart_sec, sec_apply, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
  have hγ := Q.coc T.left a.left b.left T.hom (by rw [Category.comp_id]; exact a.w.symm)
    (by rw [Category.comp_id]; exact b.w.symm) (a.w.trans b.w.symm)
  unfold chartIso
  rw [← hγ, Iso.inv_hom_id_assoc]
  exact C.transition_coords _ _ _ v

lemma sec_sum (a : T ⟶ Over.mk p) (v : Fin n → Γ(T.left, ⊤)) :
    sec Q a v = ∑ i, v i • (frame Q a).inv.app ⊤ (generator T.left n i) := by
  rw [sec_apply, freeBundleSectionEquiv_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Scheme.Modules.Hom.app_smul, ← std_inv]
  rfl

lemma sec_smul (a : T ⟶ Over.mk p) (r : Γ(T.left, ⊤)) (v : Fin n → Γ(T.left, ⊤)) :
    sec Q a (r • v) = r • sec Q a v := by
  rw [sec_sum, sec_sum, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]

lemma map_vector (g : W ⟶ T) (a : T ⟶ Over.mk p) (i : Fin n) :
    PulledSection.map M g ((frame Q a).inv.app ⊤ (generator T.left n i)) =
      (frame Q (g ≫ a)).inv.app ⊤ (generator W.left n i) := by
  classical
  have h := sec_natural Q g a (fun j => if j = i then 1 else 0)
  rw [sec_sum, sec_sum] at h
  simpa [ite_smul] using h

open CategoryTheory.Limits

variable (p) [Flat p] [Surjective p]

/-- A property of sections can be tested after passage to schemes with a lift,
when the property is equality. -/
lemma sections_ext {s t : PulledSection M T}
    (h : ∀ {W : Over S} (g : W ⟶ T) (_ : W ⟶ Over.mk p),
      PulledSection.map M g s = PulledSection.map M g t) : s = t := by
  let U := Over.mk (pullback.snd p T.hom ≫ T.hom)
  let g : U ⟶ T := Over.homMk (pullback.snd p T.hom) rfl
  have : Flat g.left := inferInstanceAs (Flat (pullback.snd p T.hom))
  have : Surjective g.left := inferInstanceAs (Surjective (pullback.snd p T.hom))
  exact map_inj M g (h g (Over.homMk (pullback.fst p T.hom) pullback.condition))

/-- Glue sections supplied on all lifted tests. The restriction law allows a
completely arbitrary choice of lift on the smaller test. -/
lemma glue_sections [IsAffineHom p] [M.IsQuasicoherent]
    (s : ∀ {W : Over S}, (W ⟶ T) → (W ⟶ Over.mk p) → PulledSection M W)
    (h : ∀ {W Z : Over S} (g : W ⟶ T) (a : W ⟶ Over.mk p) (b : Z ⟶ W) (c : Z ⟶ Over.mk p),
      PulledSection.map M b (s g a) = s (b ≫ g) c) :
    ∃ t : PulledSection M T, ∀ {W : Over S} (g : W ⟶ T) (a : W ⟶ Over.mk p),
      PulledSection.map M g t = s g a := by
  let U := Over.mk (pullback.snd p T.hom ≫ T.hom)
  let g : U ⟶ T := Over.homMk (pullback.snd p T.hom) rfl
  let a : U ⟶ Over.mk p := Over.homMk (pullback.fst p T.hom) pullback.condition
  have : IsAffineHom g.left := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback p T.hom) inferInstance
  have : Flat g.left := inferInstanceAs (Flat (pullback.snd p T.hom))
  have : Surjective g.left := inferInstanceAs (Surjective (pullback.snd p T.hom))
  have hs : SectionCompatible M g (s g a) := by
    intro Z u v huv
    rw [← map_eq, ← map_eq, h g a u (u ≫ a), h g a v (u ≫ a), huv]
  obtain ⟨t, ht, -⟩ := RelativeUnipotent.existsUnique_section_of_compatible M g _ hs
  rw [← map_eq] at ht
  refine ⟨t, ?_⟩
  intro W b c
  let l : W ⟶ U := Over.homMk (pullback.lift c.left b.left (c.w.trans b.w.symm)) (by
    change pullback.lift _ _ _ ≫ (pullback.snd p T.hom ≫ T.hom) = W.hom
    rw [← Category.assoc, pullback.lift_snd, Over.w])
  have hl : l ≫ g = b := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  rw [← hl, ← map_comp, ht, h g a l c]

end Cocycle

end Langlands.Ngo.GradeDescent
