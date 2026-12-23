import Langlands.Endoscopy.CoTempered.ComponentSupport
import Langlands.Representation.Jacquet.CoefficientRestrictedFiltration

/-! # The Jacquet module of an actual support grade -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Langlands.Aubert.Twisted Jacquet.Localization
universe g i v r

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} (C : IndexTwo.TerminalData D ι)
    (A : SmoothRep.{0,g,max g v} ℂ G) (s : Finset ι)
    {n : ℕ} (t : ObjectRepFiltration (source C A s) n) (j : Fin n)
    (hU : IsLimitOfCompactSubgroups (C.U s))
    (Y : Rep.{r} ℂ (C.P s))
    (p : (t.subrepresentation j.succ).toRepresentation.IntertwiningMap Y.ρ)
    (hp : Function.Surjective p)
    (hk : ∀ f : t.subrepresentation j.succ, p f = 0 ↔ f.val ∈ t.subrepresentation j.castSucc)

local notation "N" => Subgroup.subgroupOf (C.U s) (C.P s)
local notation "R" => SmoothRep.restrictSubgroup H A
local notation "S" => t.subrepresentation j.succ
local notation "z" => filtration C A s t

/-- Unnormalized coinvariants of the model with the action of the whole
parabolic, as used in the composite of normalized Jacquet and induction. -/
def coinvariants : Rep.{r} ℂ (C.P s) :=
  letI : (N).Normal := (C.dec s).normal
  Rep.of ((action Y.ρ N 1 ⊤ (by simp only [Subgroup.normalizer_eq_top, le_refl])
    (isInvariant_one _ _ _)).comp (Subgroup.topEquiv.symm.toMonoidHom))

/-- The projection to unnormalized coinvariants in the parabolic. -/
def quotient : Y.ρ.IntertwiningMap (coinvariants C s Y).ρ where
  toLinearMap := mk Y.ρ N 1
  isIntertwining' _ := rfl

/-- The class of a vector in the upper support space, after taking the
ambient Jacquet module and then the grade. -/
def gradeClass : (S).toRepresentation.IntertwiningMap ((z).gradedRepresentation j).ρ :=
  let f : (S).toRepresentation.IntertwiningMap ((z).subrepresentation j.succ).toRepresentation := {
    toLinearMap := {
      toFun x := ⟨projection C A s x.val, x.val, x.property, rfl⟩
      map_add' _ _ := Subtype.ext (map_add (projection C A s) _ _)
      map_smul' _ _ := Subtype.ext (map_smul (projection C A s) _ _) }
    isIntertwining' g := LinearMap.ext fun x => Subtype.ext
      (Representation.IntertwiningMap.isIntertwining _ _ (projection C A s) g x.val) }
  ((z).gradedProjection j).hom.comp f

theorem gradeClass_surjective : Function.Surjective (gradeClass C A s t j) := by
  intro x
  obtain ⟨⟨_, f, hf, rfl⟩, rfl⟩ := (z).gradedProjection_surjective j x
  exact ⟨⟨f, hf⟩, rfl⟩

theorem gradeClass_eq_zero (f : (S).toSubmodule) :
    gradeClass C A s t j f = 0 ↔ projection C A s f.val ∈ (z).subrepresentation j.castSucc :=
  (z).gradedProjection_eq_zero_iff j ⟨projection C A s f.val, f.val, f.property, rfl⟩

include hU in
private theorem proj_zero (f : (S).toSubmodule) :
    projection C A s f.val = 0 ↔ f ∈ relations (S).toRepresentation N 1 := by
  let m : (S).toRepresentation.IntertwiningMap (source C A s).ρ := {
    toLinearMap := (S).toSubmodule.subtype
    isIntertwining' _ := rfl }
  have hN : IsLimitOfCompactSubgroups N := Coefficient.nested_isLimitOfCompactSubgroups
    (C.U s) (C.P s) (C.dec s).unipotent_le hU
  let k := Jacquet.Localization.map N 1 ⊥ bot_le (isInvariant_one N ⊥ bot_le) m
  have hk' : Function.Injective k := map_injective_of_smooth N hN 1
    (IsLocallyConstant.const 1) ⊥ bot_le (isInvariant_one N ⊥ bot_le) m
    Subtype.val_injective (isSmooth_comp (C.P s).subtype continuous_subtype_val (R).isSmooth)
  let e := transportEquiv (source C A s).ρ (R).representation N (C.U s) 1 1
    (Subgroup.subgroupOfEquivOfLe (C.dec s).unipotent_le)
    (LinearEquiv.refl ℂ (R)) (fun _ _ => rfl) (fun _ => rfl)
  change e (k (mk (S).toRepresentation N 1 f)) = 0 ↔ _
  rw [← mk_eq_zero, map_eq_zero_iff _ e.injective, map_eq_zero_iff _ hk']

include hU hp hk in
/-- The class in the image grade vanishes precisely when the corresponding
model vector is a relation for the radical. -/
theorem gradeClass_kernel (f : (S).toSubmodule) : gradeClass C A s t j f = 0 ↔ quotient C s Y (p f) = 0 := by
  rw [gradeClass_eq_zero]
  change _ ↔ mk Y.ρ N 1 (p f) = 0
  rw [mk_eq_zero, ← relations_map_of_surjective N 1 p hp]
  constructor
  · rintro ⟨b, hb, he⟩
    let b' : (S).toSubmodule := ⟨b, t.monotone_subrepresentation (Fin.castSucc_le_succ j) hb⟩
    refine ⟨f - b', (proj_zero C A s t j hU _).mp ?_, ?_⟩
    · change projection C A s (f.val - b) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr he.symm
    · change p (f - b') = p f
      rw [map_sub, (hk b').mpr hb, sub_zero]
  · rintro ⟨b, hb, he⟩
    refine ⟨(f - b).val, (hk _).mp ?_, ?_⟩
    · rw [map_sub]
      exact sub_eq_zero.mpr he.symm
    · change projection C A s (f.val - b.val) = projection C A s f.val
      rw [map_sub, (proj_zero C A s t j hU b).mpr hb, sub_zero]

local notation "γ" => gradeClass C A s t j

/-- Comparison with coinvariants of any concrete model for the support grade. -/
def compareGrade : ((z).gradedRepresentation j).ρ.Equiv (coinvariants C s Y).ρ := by
  let r := (quotient C s Y).comp p
  have hker : (γ).toLinearMap.ker ≤ r.toLinearMap.ker :=
    fun x => (gradeClass_kernel C A s t j hU Y p hp hk x).mp
  let L := (γ).toLinearMap.liftOfSurjective (gradeClass_surjective C A s t j)
    ⟨r.toLinearMap, hker⟩
  have hL (x : (S).toSubmodule) : L (γ x) = r x :=
    LinearMap.equivOfSurjective_apply (gradeClass_surjective C A s t j) hker
  let F : ((z).gradedRepresentation j).ρ.IntertwiningMap (coinvariants C s Y).ρ := {
    toLinearMap := L
    isIntertwining' := by
      intro b
      apply LinearMap.ext
      intro x
      obtain ⟨a, rfl⟩ := gradeClass_surjective C A s t j x
      change L (((z).gradedRepresentation j).ρ b (γ a)) = (coinvariants C s Y).ρ b (L (γ a))
      rw [← Representation.IntertwiningMap.isIntertwining _ _ (γ), hL, hL]
      exact Representation.IntertwiningMap.isIntertwining _ _ r b a }
  refine F.ofBijective ⟨?_, ?_⟩
  · intro x y h
    apply sub_eq_zero.mp
    have hz : L (x - y) = 0 := (map_sub L x y).trans (sub_eq_zero.mpr h)
    obtain ⟨a, ha⟩ := gradeClass_surjective C A s t j (x - y)
    rw [← ha, hL] at hz
    exact ha.symm.trans ((gradeClass_kernel C A s t j hU Y p hp hk a).mpr hz)
  · intro y
    obtain ⟨b, rfl⟩ := mk_surjective Y.ρ N 1 y
    obtain ⟨a, rfl⟩ := hp b
    exact ⟨γ a, hL a⟩

local notation "e" => compareGrade C A s t j hU Y p hp hk

theorem compareGrade_class (f : (S).toSubmodule) :
    e (γ f) = quotient C s Y (p f) := by
  let r := (quotient C s Y).comp p
  have hker : (γ).toLinearMap.ker ≤ r.toLinearMap.ker :=
    fun x => (gradeClass_kernel C A s t j hU Y p hp hk x).mp
  exact LinearMap.equivOfSurjective_apply (gradeClass_surjective C A s t j) hker

variable (hs : s.map C.action.a.toEmbedding = s)
    (ht : ∀ j x, x ∈ t.subrepresentation j → A.representation D.ε x ∈ t.subrepresentation j)

theorem compareGrade_action (f : (S).toSubmodule) :
    e ((z).gradedEndomorphism (op C A s hs) (preserves C A s t hs ht) j (γ f)) =
      quotient C s Y (p (t.stepEndomorphism (A.representation D.ε) ht j.succ f)) :=
  compareGrade_class C A s t j hU Y p hp hk (t.stepEndomorphism (A.representation D.ε) ht j.succ f)

/-- The component endomorphism on the coinvariants of the support model. -/
def descended : Module.End ℂ (coinvariants C s Y) :=
  (e).toLinearEquiv.toLinearMap ∘ₗ
    (z).gradedEndomorphism (op C A s hs) (preserves C A s t hs ht) j ∘ₗ
    (e).symm.toLinearEquiv.toLinearMap

theorem descended_quotient (B : Module.End ℂ Y)
    (hB : ∀ f, B (p f) = p (t.stepEndomorphism (A.representation D.ε) ht j.succ f))
    (y : Y) :
    descended C A s t j hU Y p hp hk hs ht (quotient C s Y y) = quotient C s Y (B y) := by
  obtain ⟨f, rfl⟩ := hp y
  change e ((z).gradedEndomorphism (op C A s hs) (preserves C A s t hs ht) j
    ((e).symm (quotient C s Y (p f)))) = _
  rw [← compareGrade_class C A s t j hU Y p hp hk, Representation.Equiv.symm_apply_apply,
    compareGrade_action, hB]

end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
